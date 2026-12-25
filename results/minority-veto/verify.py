"""Compare safe manipulation, taken from its definition, with partial lists.

Every anonymous winner-monotone rule is enumerated for the listed numbers of
voters and alternatives. For each voter i, set K of known voters and list of
their ballots, the definition is tested over all weak orders with a unique
top, including indifference below it. The optional check is exact and uses
only the standard library. Requires Python 3.10 or later.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def require(condition, witness):
    if not condition:
        raise ValueError(witness)


def preferences(m):
    """Weak orders with a unique top, as utility levels 0, 1, ..., grouped by top."""
    by_top = [[] for _ in range(m)]
    for u in product(range(m), repeat=m):
        if set(u) == set(range(max(u) + 1)) and u.count(max(u)) == 1:
            by_top[u.index(max(u))].append(u)
    return by_top


def replace(ballots, i, x):
    return tuple(sorted(ballots[:i] + (x,) + ballots[i+1:]))


def monotone(rule):
    return all(rule[replace(b, i, x)] == x for b, x in rule.items() for i in range(len(b)))


def rules(n, m):
    """Backtrack over sorted ballot lists, rejecting violations between assigned lists."""
    lists = list(combinations_with_replacement(range(m), n))
    # Switching one ballot of b to x gives c. The rule must not have f(b)=x
    # and f(c)!=x. Attach each constraint to the later of the two lists.
    position = {b: i for i, b in enumerate(lists)}
    constraints = [set() for _ in lists]
    for b in lists:
        for i in range(n):
            for x in range(m):
                c = replace(b, i, x)
                if c != b:
                    constraints[max(position[b], position[c])].add((b, c, x))
    rule = {}

    def extend(i):
        if i == len(lists):
            yield dict(rule)
            return
        for value in range(m):
            rule[lists[i]] = value
            if all(rule[b] != x or rule[c] == x for b, c, x in constraints[i]):
                yield from extend(i + 1)
        del rule[lists[i]]

    yield from extend(0)


def situations(n, m):
    """Outcome tables for every voter i, set K and list of known ballots.

    Profiles are sorted because the rule is anonymous. Choices of i, K and the
    list that give literally the same set of rows are tested once.
    """
    result = {}
    choices = 0
    for i in range(n):
        others = [j for j in range(n) if j != i]
        for k in range(n):
            for known in combinations(others, k):
                hidden = [j for j in others if j not in known]
                for s in product(range(m), repeat=k):
                    table = set()
                    choices += 1
                    for u in product(range(m), repeat=n-k-1):
                        ballots = [None] * n
                        for j, x in zip(known, s):
                            ballots[j] = x
                        for j, x in zip(hidden, u):
                            ballots[j] = x
                        row = []
                        for x in range(m):
                            ballots[i] = x
                            row.append(tuple(sorted(ballots)))
                        table.add(tuple(row))
                    result.setdefault((k, frozenset(table)), s)
    return choices, [(k, s, table) for (k, table), s in result.items()]


def safe_manipulation(outcomes, by_top):
    """outcomes[u][report] is the winner. Apply the definition literally."""
    m = len(by_top)
    for p in range(m):
        for q in range(m):
            pairs = {(row[p], row[q]) for row in outcomes}
            for level in by_top[p]:
                if all(level[new] >= level[old] for old, new in pairs) and any(
                        level[new] > level[old] for old, new in pairs):
                    return True
    return False


def check(n, m):
    by_top = preferences(m)
    choices, cases = situations(n, m)
    half = (n + 1) // 2
    total = unanimous = attaining = 0
    degrees = Counter()
    for rule in rules(n, m):
        require(monotone(rule), rule)
        total += 1
        degree = least_partial = n
        for k, s, table in cases:
            outcomes = [[rule[b] for b in row] for row in table]
            # The voter's own ballot is one of the n-k ballots outside s.
            possible = {x for row in outcomes for x in row}
            partial = 1 < len(possible) < m
            manipulable = safe_manipulation(outcomes, by_top)
            require(partial == manipulable, (n, m, rule, k, s))
            if manipulable:
                degree = min(degree, k)
            if partial:
                least_partial = min(least_partial, k)
        require(degree == least_partial, (n, m, rule))
        if all(rule[(x,) * n] == x for x in range(m)):
            unanimous += 1
            degrees[degree] += 1
            require(degree <= half, (n, m, rule, degree))
            criterion = 2 * least_partial >= n
            require(criterion == (degree == half), (n, m, rule, degree))
            attaining += degree == half
    print(f"n={n}, |X|={m}: {total} rules, {unanimous} unanimous, "
          f"{attaining} attain the bound, degrees {dict(sorted(degrees.items()))}, "
          f"{choices} choices of voter and known ballots per rule")


def brute_count(n, m):
    """Count monotone rules by filtering every map on ballot multisets."""
    lists = list(combinations_with_replacement(range(m), n))
    return sum(monotone(dict(zip(lists, values)))
               for values in product(range(m), repeat=len(lists)))


def check_examples():
    # Example 2 of the source, with a, b, c represented by 0, 1, 2.
    def example(b):
        return 1 if 1 in b else 0 if b.count(0) >= 2 else 2

    ranges = {s: {example(s + v) for v in product(range(3), repeat=3-len(s))}
              for s in [(), (0,), (1,), (2,)]}
    require(ranges == {(): {0, 1, 2}, (0,): {0, 1, 2}, (1,): {1}, (2,): {0, 1, 2}}, ranges)
    # The unanimity rule with status quo 0 leaves {q, 0} after a ballot q != 0.
    for n in range(2, 6):
        possible = {1 if set(v) == {1} else 0 for v in product(range(3), repeat=n-1)}
        require(possible == {0, 1}, (n, possible))


def main():
    for n, m in ((2, 3), (3, 3)):
        require(sum(1 for _ in rules(n, m)) == brute_count(n, m), (n, m))
    check_examples()
    for n, m in ((2, 3), (3, 3), (4, 3), (2, 4)):
        check(n, m)
    print("All checks passed.")


if __name__ == "__main__":
    main()
