"""Exhaustive finite checks for the cycle couplings of deferred acceptance.

Only the standard library is used. School s has owner s. Outsiders have labels
from m through n-1, and the unmatched outcome has label m.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd, prod


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def inverse(order):
    rank = [0] * len(order)
    for pos, student in enumerate(order):
        rank[student] = pos
    return tuple(rank)


def deferred_acceptance(reports, priorities):
    """Run proposals and rejections with strict priorities, without using the graph."""
    n, m = len(reports), len(priorities)
    next_choice = [0] * n
    seat = [-1] * m
    pending = list(range(n))
    while pending:
        i = pending.pop()
        while next_choice[i] < m:
            s = reports[i][next_choice[i]]
            next_choice[i] += 1
            j = seat[s]
            if j == -1 or priorities[s][i] < priorities[s][j]:
                seat[s] = i
                if j != -1:
                    pending.append(j)
                break
    # A student applied to all schools ranked above the final outcome.
    # At each of them the final occupant must have higher priority.
    result = [m] * n
    for s, occupant in enumerate(seat):
        require(occupant != -1, "Empty seat after DA")
        result[occupant] = s
    for i, row in enumerate(reports):
        for s in row:
            if s == result[i]:
                break
            if priorities[s][i] < priorities[s][seat[s]]:
                raise ValueError("A student has a justified objection under strict priorities")
    return tuple(result)


def orders(s, second, n):
    """The third tier contains every remaining student."""
    lower = tuple(i for i in range(n) if i != s and i not in second)
    return tuple((s,) + a + b for a, b in product(permutations(second), permutations(lower)))


def eligible(order, m):
    ahead = []
    for i in order[1:]:
        if i >= m:
            break
        ahead.append(i)
    return frozenset(ahead)


def cycles(tiers):
    m = len(tiers)
    for k in range(2, m + 1):
        for c in permutations(range(m), k):
            if c[0] == min(c) and all(c[j-1] in tiers[s] for j, s in enumerate(c)):
                yield c


def projection(law, schools):
    out = Counter()
    for draws, weight in law.items():
        out[tuple(draws[s] for s in schools)] += weight
    return out


def cycle_law(base, tiers, cycle, higher_order):
    """Calculate the new mass of every tuple of complete priority orders."""
    m = len(tiers)
    pred = {s: cycle[j-1] for j, s in enumerate(cycle)}
    q = [Q(sum(i >= m for i in t), len(t)) for t in tiers]
    d = [q[s] / (len(tiers[s]) - 1) if s in pred else Q(0) for s in range(m)]
    w = prod(q[s] + d[s] for s in range(m))
    p = [Q(1, len(tiers[s])) for s in cycle]
    epsilon = prod(p) * (1 - max(p)) / max(p)
    law = {}
    seen = Q(0)
    for draws, weight in base.items():
        sets = [eligible(row, m) for row in draws]
        if any(e and (s not in pred or e != {pred[s]}) for s, e in enumerate(sets)):
            law[draws] = weight
            continue
        seen += weight
        bits = [bool(sets[s]) for s in cycle]
        old = prod(x if b else 1-x for x, b in zip(p, bits))
        if higher_order:
            new = old + (-1)**bits.count(False) * epsilon
        else:
            hi = min((x for x, b in zip(p, bits) if b), default=Q(1))
            lo = max((x for x, b in zip(p, bits) if not b), default=Q(0))
            new = max(Q(0), hi - lo)
        law[draws] = weight * new / old
    require(seen == w, "Wrong conditioning probability")
    require(min(law.values()) >= 0 and sum(law.values()) == 1, "Invalid coupling")
    if higher_order:
        for omitted in cycle:
            fields = [s for s in range(m) if s != omitted]
            require(projection(law, fields) == projection(base, fields),
                    "Joint law changed after omitting a cycle school")
    else:
        for s in range(m):
            require(projection(law, [s]) == projection(base, [s]),
                    "Marginal priority law changed")
    gain = w * (epsilon if higher_order else min(p) - prod(p))
    require(gain > 0, "A feasible cycle must have positive gain")
    return law, gain


def audit_common_order(n, tiers, base):
    """Compare STB, MTB and aligned wins on a two-school market."""
    common = Counter()
    for order in permutations(range(n)):
        draw = tuple((s,) + tuple(i for i in order if i in t)
                     + tuple(i for i in order if i != s and i not in t)
                     for s, t in enumerate(tiers))
        common[draw] += 1
    total = sum(common.values())
    single = {draw: Q(count, total) for draw, count in common.items()}
    for s in range(2):
        require(projection(single, [s]) == projection(base, [s]),
                "Common order changed a school marginal")

    def exchange(law):
        return sum(weight for draw, weight in law.items()
                   if draw[0][1] == 1 and draw[1][1] == 0)

    coupled, gain = cycle_law(base, tiers, (0, 1), False)
    p, q = (Q(1, len(t)) for t in tiers)
    require(exchange(base) == p*q and exchange(coupled) == min(p, q)
            and gain == min(p, q) - p*q, "Two-school optimum differs")
    if all(len(t) == n - 1 for t in tiers):
        require(exchange(single) == Q(2, n*(n-1)), "Full residual STB formula differs")
    if tiers == ((1, 2), (0, 3)):
        require(exchange(single) == exchange(base) == Q(1, 4)
                and exchange(coupled) == Q(1, 2), "Disjoint comparisons differ")


def audit_support(reports, tiers, support, endowment, position, coarse):
    """Check all full assignments directly against the original priorities."""
    n, m = len(reports), len(tiers)
    stable = set()
    unrestricted_change = False
    for seats in permutations(range(n), m):
        # Every weakly stable assignment must fill the schools, since n > m.
        # Dominance without stability also requires filling all m owners' seats.
        outcome = [m] * n
        for s, i in enumerate(seats):
            outcome[i] = s
        outcome = tuple(outcome)
        if outcome != endowment and all(outcome[i] < m and
                                         position[i][outcome[i]] <= position[i][i]
                                         for i in range(m)):
            unrestricted_change = True
        blocked = False
        for i, ranking in enumerate(reports):
            for s in ranking:
                if s == outcome[i]:
                    break
                if coarse[s][i] < coarse[s][seats[s]]:
                    blocked = True
                    break
            if blocked:
                break
        if not blocked:
            stable.add(outcome)
    require(stable == support, "Coarse stable set differs from strict DA support")

    def desired(cycle):
        return all(position[i][cycle[j]] < position[i][i]
                   for j, i in enumerate(cycle[-1:] + cycle[:-1]))

    complete = tuple(tuple(i for i in range(m) if i != s) for s in range(m))
    require(unrestricted_change == any(desired(c) for c in cycles(complete)),
            "Unrestricted cycle criterion failed")
    require((len(stable) > 1) == any(desired(c) for c in cycles(tiers)),
            "Stable cycle criterion failed")


def audit_market(n, tiers):
    m = len(tiers)
    require(n > m >= 2, "Invalid market sizes")
    for s, group in enumerate(tiers):
        require(len(set(group)) == len(group) and s not in group and m <= max(group) < n,
                "Invalid second tier")
    schedules = list(product(*(orders(s, t, n) for s, t in enumerate(tiers))))
    base = dict.fromkeys(schedules, Q(1, len(schedules)))
    if m == 2 and 1 in tiers[0] and 0 in tiers[1]:
        audit_common_order(n, tiers, base)
    coarse = [[0 if s == i else 1 if i in t else 2 for i in range(n)]
              for s, t in enumerate(tiers)]
    priorities = [tuple(inverse(row) for row in draw) for draw in schedules]
    endowment = tuple(range(m)) + (m,) * (n-m)
    changes = []
    common_scale = 1
    for cycle in cycles(tiers):
        alt = list(endowment)
        for j, s in enumerate(cycle):
            alt[cycle[j-1]] = s
        for higher in (False, True):
            law, gain = cycle_law(base, tiers, cycle, higher)
            delta = [law[draw] - base[draw] for draw in schedules]
            # Scale to integers once before the preference-profile enumeration.
            scale = gain.denominator
            for x in delta:
                scale = scale * x.denominator // gcd(scale, x.denominator)
            nonzero = [(idx, int(value * scale)) for idx, value in enumerate(delta) if value]
            common_scale = common_scale * scale // gcd(common_scale, scale)
            changes.append((cycle, tuple(alt), higher, nonzero, int(gain * scale), scale))
            if m == 2 and all(len(t) == n-1 for t in tiers):
                p = Q(1, n-1)
                require(gain == p - p*p, "Two-school optimum differs")

    # Give equal weight to all ordinary cycle couplings. The integer change
    # in each cell has denominator common_scale times the cycle count.
    component_count = len(changes) // 2
    require(component_count == len(list(cycles(tiers))), "Incorrect cycle count")
    mixture_denominator = common_scale * max(component_count, 1)
    total = improved = cutoffs = 0
    for reports in product(permutations(range(m)), repeat=n):
        total += 1
        position = [inverse(row) for row in reports]
        outcomes = [deferred_acceptance(reports, priority) for priority in priorities]
        support = set(outcomes)
        audit_support(reports, tiers, support, endowment, position, coarse)
        require(endowment in support, "Endowment missing from support")
        for outcome in support:
            require(outcome[m:] == endowment[m:], "Outsider access changed")
            require(all(position[i][outcome[i]] <= position[i][i] for i in range(m)),
                    "An owner is worse off than its endowment")
        # Compare the entire change in the distribution to the predicted transfer.
        # Then add the simultaneous gains of the equally mixed common-draw couplings.
        combined = Counter()
        for cycle, alt, higher, nonzero, gain, scale in changes:
            trades = all(position[i][alt[i]] < position[i][i] for i in cycle)
            histogram = Counter()
            for idx, weight in nonzero:
                histogram[outcomes[idx]] += weight
            actual = {out: w for out, w in histogram.items() if w}
            expected = {endowment: -gain, alt: gain} if trades else {}
            require(actual == expected, "Distributional transfer differs from the formula")
            if not higher:
                for out, w in actual.items():
                    combined[out] += w * (common_scale // scale)
        require(sum(combined.values()) == 0, "Unbalanced mixture transfer")
        for out, weight in Counter(outcomes).items():
            require(weight * mixture_denominator + combined[out] * len(schedules) >= 0,
                    "Negative assignment probability")
        for i in range(m):
            for k in range(1, m + 1):
                values = {position[i][out[i]] < k for out in support}
                shift = sum(w for out, w in combined.items() if position[i][out[i]] < k)
                require(shift >= 0 and (shift > 0) == (len(values) == 2),
                        "Cutoff gains do not coincide with variability")
                cutoffs += shift > 0
        improved += len(support) > 1
    require((improved > 0) == bool(changes), "Cycle criterion failed")
    return total, total*len(priorities), improved, cutoffs


def run():
    markets = [
        (3, ((1, 2), (0, 2))),
        (4, ((1, 2, 3), (0, 2, 3))),
        (4, ((1, 2), (0, 3))),
        (3, ((2,), (2,))),
        (5, ((1, 2, 3, 4), (0, 2, 3, 4))),
        (5, ((1, 2), (0, 2, 3))),
        (4, ((1, 2, 3), (0, 2, 3), (0, 1, 3))),
        (4, ((2, 3), (0, 3), (1, 3))),
        (4, ((1, 2, 3), (0, 3), (1, 3))),
        (4, ((3,), (0, 3), (0, 1, 3))),
    ]
    stats = [audit_market(n, tiers) for n, tiers in markets]
    totals = [sum(col) for col in zip(*stats)]
    require(totals == [5296, 372392, 1274, 4444], "Unexpected enumeration totals")
    print("Markets", len(markets))
    print("Complete student profiles", totals[0])
    print("Strict DA runs", totals[1])
    print("Profiles with an improvement", totals[2])
    print("Strict student cutoff gains", totals[3])
    print("All stability, support, cycle, STB, distribution, marginal and cutoff checks passed")


def check_tree_examples():
    """Finite checks of the joint-law construction for paired cycles.

    Labels are zero based. A pair consists of schools 2j and 2j+1. Each pair
    except pair zero links its first owner to the second school of its parent.
    One outsider has label m. All lower tiers are singletons. For each owner
    we vary the relative order of every school where it is in the first or
    second tier. We put the remaining schools last in increasing order. These
    are representative complete profiles, not every ranking on all schools.
    """
    from collections import Counter
    from itertools import permutations, product
    from math import factorial, prod


    def require(condition, message):
        if not condition:
            raise ValueError(message)


    def da(reports, orders):
        m = len(orders)
        held = [None] * m
        next_pos = [0] * len(reports)
        pending = list(range(len(reports)))
        while pending:
            i = pending.pop()
            if next_pos[i] == m:
                continue
            s = reports[i][next_pos[i]]
            next_pos[i] += 1
            j = held[s]
            if j is None or orders[s].index(i) < orders[s].index(j):
                held[s] = i
                if j is not None:
                    pending.append(j)
            else:
                pending.append(i)
        outcome = [m] * len(reports)
        for s, i in enumerate(held):
            require(i is not None, "Vacancy")
            outcome[i] = s
        for i, row in enumerate(reports):
            for s in row:
                if s == outcome[i]:
                    break
                if orders[s].index(i) < orders[s].index(held[s]):
                    raise ValueError("Blocking pair")
        return outcome


    def audit(parents):
        m = 2 * (len(parents) + 1)
        children = [[] for _ in range(m)]
        for j, parent in enumerate(parents, start=1):
            require(0 <= parent < j, "Invalid parent")
            children[2*parent + 1].append(2*j)
        tiers = [tuple(children[s]) + (s ^ 1, m) for s in range(m)]
        baseline_size = prod(factorial(len(row)) for row in tiers)
        if m == 4:
            require(baseline_size == 48, "Unexpected four-school denominator")
        variants = []
        for s, row in enumerate(tiers):
            lower = tuple(i for i in range(m) if i != s and i not in row)
            variants.append(((s, m) + row[:-1] + lower, (s,) + row + lower))
        # Signed changes are in units of one baseline draw. All other draws
        # have zero change. Each affected draw has baseline mass one unit.
        changes = [(orders, (-1)**sum(order[1] == m for order in orders))
                   for orders in product(*variants)]
        require(sum(change for _, change in changes) == 0, "Missing mass")
        require(all(1 + change >= 0 for _, change in changes), "Negative weight")
        for omitted in range(m):
            delta = Counter()
            for orders, change in changes:
                delta[orders[:omitted] + orders[omitted+1:]] += change
            require(not any(delta.values()), "A proper marginal changed")

        rankings = []
        for i in range(m):
            relevant = tuple(s for s in range(m) if s == i or i in tiers[s])
            tail = tuple(s for s in range(m) if s not in relevant)
            rankings.append([row + tail for row in permutations(relevant)])
        rankings.append(list(permutations(range(m))) if m == 4 else [tuple(range(m))])
        total = strict = 0
        for reports in product(*rankings):
            total += 1
            transfers = [Counter() for _ in reports]
            for orders, change in changes:
                outcome = da(reports, orders)
                for i, assigned in enumerate(outcome):
                    transfers[i][assigned] += change
            wants = all(reports[i].index(i ^ 1) < reports[i].index(i) for i in range(m))
            linked = all(row.index(i+1) < row.index(2*parent + 1) < row.index(i)
                         for j, parent in enumerate(parents, start=1)
                         for i, row in [(2*j, reports[2*j])])
            expected = wants and linked
            strict += expected
            for i, weights in enumerate(transfers):
                actual = {s: w for s, w in weights.items() if w}
                predicted = {i: -1, i ^ 1: 1} if i < 2 and expected else {}
                require(actual == predicted, "Unexpected assignment change")
                cumulative = 0
                for s in reports[i]:
                    cumulative += weights[s]
                    require(cumulative >= 0, "Negative top-set gain")
        require(strict > 0, "No strict improvement")
        print("Schools", m, "parents", parents, "profiles", total, "improved", strict,
              "gain per root owner", f"1/{baseline_size}")
        return total, strict, total * len(changes)

    results = [audit(tree) for tree in [(0,), (0, 1), (0, 0)]]
    require(results == [(1152, 24, 18432), (576, 1, 36864), (576, 1, 36864)],
            "Unexpected totals")
    print("All joint law, assignment and cutoff checks passed")


if __name__ == "__main__":
    run()
    check_tree_examples()
