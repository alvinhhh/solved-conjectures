"""Finite checks for "Simultaneous recourse bounds for two rankings".

Standard library only, exact rational arithmetic, no files, no network and no
unseeded randomness. Each check goes through require(), so running Python with
-O does not switch anything off. These checks support the written proof on small
cases. They do not replace it.
"""

from fractions import Fraction
from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class Stream:
    """Small fixed linear congruential generator, for reproducible samples."""

    def __init__(self, seed):
        self.state = seed

    def below(self, bound):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2**64
        return (self.state >> 33) % bound

    def shuffled(self, m):
        items = list(range(m))
        for i in range(m - 1, 0, -1):
            j = self.below(i + 1)
            items[i], items[j] = items[j], items[i]
        return tuple(items)


# ---------------------------------------------------------------- rankings

def kendall(p, q):
    place = {g: j for j, g in enumerate(q)}
    word = [place[g] for g in p]
    return sum(a > b for a, b in combinations(word, 2))


def edits(p, q):
    """Least number of goods whose deletion makes the two orders agree."""
    place = {g: j for j, g in enumerate(q)}
    best = []
    for g in p:
        best.append(1 + max((b for b, u in zip(best, p) if place[u] < place[g]), default=0))
    return len(p) - max(best)


def overlay_cycles(p, q):
    """Cycles of the overlay of the two pairings, each started at its p-first good."""
    at_p = {g: j for j, g in enumerate(p)}
    at_q = {g: j for j, g in enumerate(q)}
    seen, cycles = set(), []
    for start in p:
        if start in seen:
            continue
        cycle, g, use_p = [], start, True
        while True:
            cycle.append(g)
            g = p[at_p[g] ^ 1] if use_p else q[at_q[g] ^ 1]
            use_p = not use_p
            if g == start:
                break
        seen.update(cycle)
        cycles.append(cycle)
    return cycles


# ---------------------------------------------------------------- the rule
# For fixed marks, the colour of a good is one fair bit plus a parity. It is
# stored as (index of the bit, parity), with index -1 for the extra bit.
# Averaging over the bits is then exact and needs no enumeration.

def base_rule(p, marks):
    colour, governor = [None] * len(p), None
    for i in range(0, len(p), 2):
        for j in (i, i + 1):
            if marks >> p[j] & 1:
                governor = j
        for j in (i, i + 1):
            colour[p[j]] = (-1, j % 2) if governor is None else (p[governor], (j - governor) % 2)
    return colour


def repaired_rule(p, q, cycles, marks):
    colour = base_rule(p, marks)
    for cycle in cycles:
        if len(cycle) > 2:
            bit, parity = colour[cycle[0]]
            for t, g in enumerate(cycle):
                colour[g] = (bit, (parity + t) % 2)
    for r in (p, q):
        for i in range(0, len(r), 2):
            (a, s), (b, t) = colour[r[i]], colour[r[i + 1]]
            require(a == b and s != t, "a pair is not split")
    return colour


def twice_distance(x, y):
    """Twice the expected number of differing goods, averaged over the bits."""
    return sum(1 if a != b else 2 * (s != t) for (a, s), (b, t) in zip(x, y))


def cost_by_marks(tx, ty, m):
    """Entry k sums twice_distance over all mark sets of size k."""
    out = [0] * (m + 1)
    for marks in range(1 << m):
        out[bin(marks).count("1")] += twice_distance(tx[marks], ty[marks])
    return out


def expected_cost(by_marks, m, L):
    return Fraction(sum(c * (L - 1) ** (m - k) for k, c in enumerate(by_marks)), 2 * L**m)


def rule_table(p, q):
    cycles = overlay_cycles(p, q)
    k = kendall(p, q)
    require(sum(len(c) for c in cycles if len(c) > 2) <= 4 * k, "too many goods on long cycles")
    return [repaired_rule(p, q, cycles, marks) for marks in range(1 << len(p))]


def check_transition(tx, ty, m, k, h):
    """Upper bound of part (a) for every L. Returns the largest cost / B_L."""
    by_marks, worst = cost_by_marks(tx, ty, m), Fraction(0)
    for L in range(1, m + 1):
        cost = expected_cost(by_marks, m, L)
        require(cost <= min(Fraction(m), 8 * k + Fraction(m, L) + 2 * h * L), "upper bound fails")
        require(cost <= 8 * k + Fraction(m, L) + (2 * L - 1) * h, "sharper upper bound fails")
        worst = max(worst, cost / min(Fraction(m), k + Fraction(m, L) + h * L))
    return worst


def check_upper_four_goods():
    """All transitions for m = 4. Relabelling lets the first ranking be the identity."""
    m, ident = 4, tuple(range(4))
    perms = list(permutations(ident))
    table = {(p, q): rule_table(p, q) for p in perms for q in perms}
    kd = {(p, q): kendall(p, q) for p in perms for q in perms}
    ed = {(p, q): edits(p, q) for p in perms for q in perms}
    count, worst = 0, Fraction(0)
    for q in perms:
        for p2, q2 in table:
            h = max(ed[ident, p2], ed[q, q2])
            if h:
                k = max(kd[ident, q], kd[p2, q2])
                worst = max(worst, check_transition(table[ident, q], table[p2, q2], m, k, h))
                count += 1
    return count, worst


def check_upper_common_ranking(m):
    """All common rankings, starting from the identity, so that K = 0."""
    ident = tuple(range(m))
    start = rule_table(ident, ident)
    count, worst = 0, Fraction(0)
    for p in permutations(ident):
        h = edits(ident, p)
        if h:
            worst = max(worst, check_transition(start, rule_table(p, p), m, 0, h))
            count += 1
    return count, worst


def moved(p, times, stream):
    p = list(p)
    for _ in range(times):
        g = p.pop(stream.below(len(p)))
        p.insert(stream.below(len(p) + 1), g)
    return tuple(p)


def check_upper_sample(m, trials, stream):
    count, worst = 0, Fraction(0)
    for _ in range(trials):
        p = stream.shuffled(m)
        q = list(p)
        for _ in range(stream.below(4)):
            i = stream.below(m - 1)
            q[i], q[i + 1] = q[i + 1], q[i]
        p2 = moved(p, 1 + stream.below(3), stream)
        q2 = moved(q, stream.below(3), stream)
        h = max(edits(p, p2), edits(q, q2))
        if h:
            k = max(kendall(p, q), kendall(p2, q2))
            worst = max(worst, check_transition(rule_table(p, q), rule_table(p2, q2), m, k, h))
            count += 1
    return count, worst


# ---------------------------------------------------------------- lower bounds

def word(spins):
    return [v for s in spins for v in (s, 1 - s)]


def check_single_moves(n):
    """The two moves of Lemma 4, for every spin word."""
    count = 0
    for s in product((0, 1), repeat=n):
        x = word(s)
        y = x[1:] + x[:1]
        broken = sum(y[2 * i] == y[2 * i + 1] for i in range(n))
        changes = sum(s[i] != s[(i + 1) % n] for i in range(n))
        require(broken == changes and changes >= 2 * (s[0] != s[1]), "long move")
        y = [x[0], x[2], x[1], x[3]] + x[4:]
        broken = sum(y[2 * i] == y[2 * i + 1] for i in range(n))
        require(broken == 2 * (s[0] == s[1]), "exchange")
        count += 1
    return count


def check_windows(n, R):
    """The pointwise inequality behind Lemma 5, for every pair of spin words."""
    windows = [(a, a + R) for a in range(0, n - 2 * R + 1, 2 * R)]
    order = list(range(2 * n))
    for _, c in windows:
        order[2 * c:2 * c + 2 * R] = order[2 * c + 1:2 * c + 2 * R] + [2 * c]
    require(edits(tuple(range(2 * n)), tuple(order)) == len(windows), "move size")
    pairs = [(c - r, c + r - 1) for _, c in windows for r in range(1, R + 1)]
    require(len({i for pair in pairs for i in pair}) == 2 * R * len(windows), "positions overlap")
    count = 0
    for s in product((0, 1), repeat=n):
        x = word(s)
        y = [x[j] for j in order]
        for i, j in pairs:
            require(y[2 * i] == s[i] and y[2 * j] == 1 - s[j], "rotation bookkeeping")
        for t in product((0, 1), repeat=n):
            z = word(t)
            forced = sum(1 - (s[i] != s[j]) - (t[i] != t[j]) for i, j in pairs)
            require(sum(a != b for a, b in zip(y, z)) >= forced, "window inequality")
            count += 1
    return count


def splittings(p, q):
    """Every allocation that splits the pairs of both rankings."""
    cycles = overlay_cycles(p, q)
    for bits in product((0, 1), repeat=len(cycles)):
        a = [None] * len(p)
        for bit, cycle in zip(bits, cycles):
            for t, g in enumerate(cycle):
                a[g] = (bit + t) % 2
        for r in (p, q):
            require(all(a[r[i]] != a[r[i + 1]] for i in range(0, len(r), 2)), "not a splitting")
        yield tuple(a)


def exchange(p, i):
    p = list(p)
    p[i], p[i + 1] = p[i + 1], p[i]
    return tuple(p)


def check_merging(m, l):
    ident = tuple(range(m))
    q1 = tuple(list(range(1, l)) + [0] + list(range(l + 1, 2 * l)) + [l] + list(range(2 * l, m)))
    q2 = exchange(q1, l)
    q0, q3 = exchange(q1, l - 1), exchange(q2, l - 1)
    require([kendall(ident, q) for q in (q0, q1, q2, q3)]
            == [2 * l - 1, 2 * l - 2, 2 * l - 1, 2 * l], "Kendall values")
    require(all(edits(a, b) == 1 for a, b in ((q0, q1), (q1, q2), (q2, q3))), "steps")
    gap = min(sum(a != b for a, b in zip(x, y))
              for x in splittings(ident, q0) for y in splittings(ident, q3))
    require(gap == l, "forced distance")


# ---------------------------------------------------------------- constants

def derived_common_bound(m, A, top):
    """Best bounds on f(1..top) from f >= A, Lemma 5 and monotonicity only."""
    n, best, out = m // 2, Fraction(A), []
    for h in range(1, top + 1):
        for R in range(1, n // 2 + 1):
            if n // (2 * R) >= h + 4 * A:
                best = max(best, Fraction(h * R, 2))
        out.append(best)
    return out


def check_constants(m):
    """Lemma 6 and the constant 203, for A in quarter steps and budgets in half steps.

    The merging bound is constant for K in [4j, 4j + 4) and B_L grows with K,
    so the ends of these intervals cover every half-integer K.
    """
    ends = [Fraction(0)] + [e for j in range(2, m // 4 + 2) for e in (4 * j - Fraction(1, 2), 4 * j)]
    count = 0
    for quarter in range(4, 4 * m + 1):
        A = Fraction(quarter, 4)
        f = derived_common_bound(m, A, m + 1)
        for h, value in enumerate(f, 1):
            require(value >= min(Fraction(m), h * m / A) / 96, "Lemma 6")
        L = int(m / A)
        require(1 <= L <= m, "range of L")
        for h2 in range(2, 2 * m + 3):
            h, base = Fraction(h2, 2), f[h2 // 2 - 1]
            for K in ends:
                M = min(K, m)
                merged = Fraction(2 * int(M / 4), 3) if M >= 8 else Fraction(0)
                cost = max(base, merged)
                require(203 * cost >= min(Fraction(m), K + Fraction(m, L) + h * L), "constant 203")
                count += 1
    return count


def check_unknown_budget(limit):
    """Corollary 3 in sixth powers, for the explicit rule with L = ceil(m^(1/3))."""
    count = 0
    for m in range(4, limit + 1, 2):
        L = 1
        while L**3 < m:
            L += 1
        for h in range(1, m + 1):
            bound = min(Fraction(m), Fraction(m, L) + 2 * h * L)
            require(bound**6 <= 5**6 * m * (Fraction(h) * m) ** 3, "loss of the explicit rule")
            count += 1
    return count


def show(name, count, worst):
    print(f"{name}: {count} transitions, largest cost / B_L = {worst} <= 8")


def main():
    show("upper bound, m = 4, all profiles", *check_upper_four_goods())
    show("upper bound, m = 6, all common rankings", *check_upper_common_ranking(6))
    stream = Stream(4471)
    for m, trials in ((6, 300), (8, 120), (10, 40)):
        show(f"upper bound, m = {m}, fixed sample", *check_upper_sample(m, trials, stream))
    print("single moves:", sum(check_single_moves(n) for n in range(2, 11)), "words")
    print("windows:", sum(check_windows(n, R) for n, R in ((2, 1), (5, 1), (6, 1), (8, 2), (7, 3))),
          "pairs of words")
    cases = [(m, l) for l in (4, 6, 8) for m in range(2 * l, 2 * l + 7, 2)]
    for m, l in cases:
        check_merging(m, l)
    print("cycle merging:", len(cases), "cases")
    print("lower-bound constants:", sum(check_constants(m) for m in (4, 6, 8, 10, 12, 20, 42)),
          "budget triples")
    print("unknown budget:", check_unknown_budget(200), "pairs (m, h)")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
