#!/usr/bin/env python3
"""Exact small-case checks for the sharp PMMS constant of tie-broken MNW.

Run:  python3 verify.py [K ...]      (also valid with -O; standard library only)

Optional arguments are extra rational values of k such as 9/4 or 2.6; each is
put through sections 1-3 below. Require 1 < k <= 100 and denominator <= 200.  Exit status 0 means every check passed.

Setting.  Goods are indivisible and agent i values a bundle S at
v_i(S) = |S| + (k-1) r_i(S), where r_i is a matroid rank function and k > 1.
An MNW allocation maximises the number of agents with positive value and then
the product of the positive values.  PMMS, MMS and EFX ratios are the largest
alpha <= 1 for which the allocation is alpha-PMMS, alpha-MMS, alpha-EFX.

Statement under test.  Put c = k-1 and

    D(k) = sup over integers r >= 1 of  floor(ceil(c r) / 2) / r.

Claim: every instance has an MNW allocation that is k/(k+D)-PMMS, and no
larger constant works.  For integer k this is 2k/(3k-1).

What is checked (exact rational arithmetic, no floating point):

1. D(k) for rational k.  With c = p/q in lowest terms the numerator satisfies
   N(r+2q) = N(r) + p, so N(r+2qj)/(r+2qj) lies between N(r)/r and p/(2q) = c/2,
   and r = 2q gives exactly c/2.  Hence D is the maximum over r = 1..2q.  The
   recurrence and the resulting bound are re-tested on three further periods.
   Also: c/2 <= D < k/2, D = c/2 iff k is an integer, hand-computed values.
2. The arithmetic step where D enters the proof: integers h >= 1 and e > D h
   satisfy 2e - c h >= 1, and this fails for a smaller D.
3. Witness family (agent 1: uniform matroid of rank t; other agents: rank 0;
   t + (n-1) ceil(kt) goods).  The MNW size vector (t, ceil(kt), ...) is unique
   among all size vectors, every MNW allocation has PMMS ratio exactly
   kt / (kt + floor(ceil(ct)/2)), and the ratio equals k/(k+D) at the t that
   attains D.  EFX and MMS ratios of the same family are computed as well.
4. Explicit matroid instances, by enumeration of every allocation: instances
   in which MNW allocations are tied and differ in fairness, and small witness
   instances as a cross-check of section 3.
5. Negative controls: false variants of the claims, which must be rejected.

Limitations.

* This is finite evidence, not a proof.  The existence claim "every instance
  has a good MNW allocation" is only confirmed on the instances listed here;
  no search over instances is made.
* The tie-breaking rule of the proof is not implemented.  Section 4 only
  reports whether some MNW allocation of the instance meets the bounds.
* Rational k only.  Irrational k is outside the scope of the script.
* Section 3 uses that both valuations depend on bundle sizes only, so that an
  allocation is MNW iff its size vector is optimal.  Full enumeration confirms
  this only for the instances of section 4 (at most 8 goods).
* The explicit matroids are truncated partition matroids with unit capacities
  (loops, parallel classes, a rank cap).  Their rank axioms are re-tested.
* MMS thresholds (k/(2k-1) for integer k, 1/2 otherwise) and EFX ratios are
  illustrated on the listed instances only.
"""

import sys
from fractions import Fraction
from itertools import permutations, product
from math import ceil, factorial

ONE = Fraction(1)


class Report:
    """Collects results; never relies on assert statements."""

    def __init__(self):
        self.checks = 0
        self.controls = 0
        self.failures = []

    def check(self, name, holds, detail=""):
        self.checks += 1
        self._line(bool(holds), name, detail)

    def control(self, name, false_claim_holds, detail=""):
        """A control passes when the deliberately false claim is rejected."""
        self.controls += 1
        self._line(not false_claim_holds, "control: " + name, detail)

    def _line(self, passed, name, detail):
        if not passed:
            self.failures.append(name)
        tail = f"  [{detail}]" if detail else ""
        print(f"  {'ok  ' if passed else 'FAIL'} {name}{tail}")


def show(x):
    return str(Fraction(x))


# --------------------------------------------------------------------------
# Section 1-2: the constant D(k)
# --------------------------------------------------------------------------

def numerator(c, r):
    """floor(ceil(c r) / 2)."""
    return ceil(c * r) // 2


def sharp_defect(k):
    """(D, list of r in one period attaining D) for rational k > 1."""
    c = k - 1
    period = 2 * c.denominator
    values = {r: Fraction(numerator(c, r), r) for r in range(1, period + 1)}
    best = max(values.values())
    return best, [r for r, value in values.items() if value == best]


def guarantee(k):
    return k / (k + sharp_defect(k)[0])


def mms_threshold(k):
    return k / (2 * k - 1) if k.denominator == 1 else Fraction(1, 2)


def check_defect(report, k, expected=None):
    c = k - 1
    p, period = c.numerator, 2 * c.denominator
    defect, attained = sharp_defect(k)
    print(f"k = {show(k)}: D = {show(defect)} at r = {attained}, "
          f"k/(k+D) = {show(guarantee(k))}")
    if expected is not None:
        report.check("D and k/(k+D) equal the hand-computed values",
                     (defect, guarantee(k)) == expected,
                     f"expected {show(expected[0])}, {show(expected[1])}")
    j, f = divmod(c, 2)
    a = 1 // f if f else 0
    formula = j + (Fraction(1, a + 1) if f else 0)
    report.check("the closed form gives D and an attaining denominator",
                 defect == formula and a + 1 in attained)
    recurrence = bounded = True
    for r in range(1, period + 1):
        low, high = sorted((Fraction(numerator(c, r), r), c / 2))
        for j in range(1, 4):
            far = r + j * period
            recurrence &= numerator(c, far) == numerator(c, r) + j * p
            bounded &= low <= Fraction(numerator(c, far), far) <= high
    report.check("N(r+2qj) = N(r) + pj and the quotient stays between "
                 "N(r)/r and c/2 (three further periods)",
                 recurrence and bounded)
    report.check("N(2q)/(2q) = c/2",
                 Fraction(numerator(c, period), period) == c / 2)
    report.check("N(r) is the largest integer Q with 2Q < c r + 1 (r <= 4q)",
                 all(2 * numerator(c, r) < c * r + 1
                     <= 2 * (numerator(c, r) + 1)
                     for r in range(1, 2 * period + 1)))
    report.check("c/2 <= D < k/2, and D = c/2 exactly when k is an integer",
                 c / 2 <= defect < k / 2
                 and (defect == c / 2) == (k.denominator == 1))
    report.check("if h >= 1 and e > D h are integers then 2e - c h >= 1 "
                 "(h <= 4q)", slack_step_holds(c, defect, 2 * period))
    report.control("the same step with D - 1/1000 in place of D",
                   slack_step_holds(c, defect - Fraction(1, 1000), 2 * period))


def slack_step_holds(c, defect, limit):
    """For every h <= limit the least integer e > defect*h has 2e - ch >= 1."""
    return all(2 * (int(defect * h // 1) + 1) - c * h >= 1
               for h in range(1, limit + 1))


# --------------------------------------------------------------------------
# Section 3: witness family, analysed through bundle sizes
# --------------------------------------------------------------------------

def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def nash_key(values):
    """(number of positive values, product of the positive values)."""
    positive = [value for value in values if value > 0]
    result = ONE
    for value in positive:
        result *= value
    return len(positive), result


def capped(have, target):
    """Largest alpha <= 1 with have >= alpha * target."""
    return ONE if target <= have else Fraction(have) / target


def witness(k, t, agents=2, big=None):
    """Size analysis of the instance with bundle sizes (t, y, ..., y).

    Agent 1 values a bundle of a goods at a + (k-1) min(t, a); every other
    agent values it at a.  `big` overrides y = ceil(kt) (used by a control).
    """
    y = ceil(k * t) if big is None else big
    goods = t + (agents - 1) * y

    def first(a):
        return a + (k - 1) * min(t, a)

    vectors = list(compositions(goods, agents))
    keys = [nash_key((first(sizes[0]),) + sizes[1:]) for sizes in vectors]
    best = max(keys)
    pair = t + y
    own = first(t)
    return {
        "y": y,
        "goods": goods,
        "optimal": [s for s, key in zip(vectors, keys) if key == best],
        "target": (t,) + (y,) * (agents - 1),
        # agent 1 against a holder of y goods; that holder against agent 1
        "pmms": min(capped(own, max(min(first(a), first(pair - a))
                                    for a in range(pair + 1))),
                    capped(y, pair // 2)),
        "efx": min(capped(own, first(y - 1)), capped(y, max(t - 1, 0))),
        "mms": min(capped(own, max(min(map(first, s)) for s in vectors)),
                   capped(y, goods // agents)),
    }


def check_witness_family(report, k, sizes=range(1, 13)):
    c = k - 1
    defect, attained = sharp_defect(k)
    bound = guarantee(k)
    unique = formula = above = efx_formula = True
    ratios = {}
    for t in sorted(set(sizes) | {attained[0]}):
        data = witness(k, t)
        y = data["y"]
        unique &= data["optimal"] == [data["target"]]
        formula &= data["pmms"] == k * t / (k * t + numerator(c, t))
        above &= (data["pmms"] >= bound
                  and (data["pmms"] == bound)
                  == (Fraction(numerator(c, t), t) == defect))
        predicted = capped(k * t, c * t + y - 1)
        efx_formula &= (data["efx"] == predicted
                        and (predicted == 1 or k / (2 * k - 1) <= predicted
                             <= k * t / ((2 * k - 1) * t - 1)))
        ratios[t] = data
    report.check("two agents: (t, ceil(kt)) is the unique MNW size vector",
                 unique, f"t = {min(ratios)}..{max(ratios)}")
    report.check("PMMS ratio is exactly kt/(kt + floor(ceil(ct)/2))", formula)
    report.check("that ratio is >= k/(k+D), with equality exactly when t "
                 "attains D", above)
    t = attained[0]
    report.check(f"sharp ratio attained at t = {t} with "
                 f"{ratios[t]['goods']} goods",
                 ratios[t]["pmms"] == bound, show(ratios[t]["pmms"]))
    report.check("EFX ratio is kt/((k-1)t + ceil(kt) - 1), within "
                 "[k/(2k-1), kt/((2k-1)t - 1)] unless it is 1", efx_formula,
                 f"t = {max(ratios)}: {show(ratios[max(ratios)]['efx'])}")


# --------------------------------------------------------------------------
# Section 4: explicit matroids, every allocation enumerated
# --------------------------------------------------------------------------

def rank_table(labels, cap):
    """Rank of every subset: min(cap, number of distinct labels present).

    A label of None marks a loop; goods with equal labels are parallel.
    """
    table = []
    for mask in range(1 << len(labels)):
        present = {label for g, label in enumerate(labels)
                   if mask >> g & 1 and label is not None}
        table.append(min(cap, len(present)))
    return table


def is_matroid_rank(table, goods):
    """r(empty) = 0, unit increase, local submodularity (these suffice)."""
    if table[0] != 0:
        return False
    for mask in range(1 << goods):
        free = [g for g in range(goods) if not mask >> g & 1]
        for a in free:
            if not 0 <= table[mask | 1 << a] - table[mask] <= 1:
                return False
            for b in free:
                if a < b and (table[mask | 1 << a] + table[mask | 1 << b]
                              < table[mask] + table[mask | 1 << a | 1 << b]):
                    return False
    return True


def analyse(k, ranks, goods):
    """All MNW allocations with their (PMMS, EFX, MMS) ratios."""
    agents = range(len(ranks))
    value = [[mask.bit_count() + (k - 1) * rank[mask]
              for mask in range(1 << goods)] for rank in ranks]
    allocations = []
    for owners in product(agents, repeat=goods):
        bundles = [0] * len(ranks)
        for g, owner in enumerate(owners):
            bundles[owner] |= 1 << g
        allocations.append(tuple(bundles))
    keys = [nash_key([value[i][b[i]] for i in agents]) for b in allocations]
    best = max(keys)
    maximin = [max(min(value[i][part] for part in b) for b in allocations)
               for i in agents]
    shares = {}

    def pair_share(i, pool):
        if (i, pool) not in shares:
            share, part = 0, pool
            while True:
                share = max(share, min(value[i][part], value[i][pool ^ part]))
                if part == 0:
                    break
                part = (part - 1) & pool
            shares[i, pool] = share
        return shares[i, pool]

    rows = {}
    for b, key in zip(allocations, keys):
        if key != best:
            continue
        pairs = list(permutations(agents, 2))
        pmms = min(capped(value[i][b[i]], pair_share(i, b[i] | b[j]))
                   for i, j in pairs)
        efx = min([capped(value[i][b[i]], value[i][b[j] & ~(1 << g)])
                   for i, j in pairs for g in range(goods) if b[j] >> g & 1]
                  + [ONE])
        mms = min(capped(value[i][b[i]], maximin[i]) for i in agents)
        rows[b] = (pmms, efx, mms)
    return best[1], rows


def bundle(names, chosen):
    return sum(1 << names.index(good) for good in chosen)


def check_tied_instance(report, title, k, names, matroids, expect):
    """An instance whose MNW allocations differ; `expect` is hand-derived."""
    goods = len(names)
    ranks = [rank_table(labels, cap) for labels, cap in matroids]
    product_value, rows = analyse(k, ranks, goods)
    pmms = [row[0] for row in rows.values()]
    bound, floor_mms = guarantee(k), mms_threshold(k)
    print(f"{title}: k = {show(k)}, {goods} goods, {len(rows)} MNW "
          f"allocations, Nash product {show(product_value)}, PMMS ratios "
          f"{', '.join(map(show, sorted(set(pmms))))}")
    report.check("both rank tables satisfy the matroid rank axioms",
                 all(is_matroid_rank(rank, goods) for rank in ranks))
    report.check("Nash product, worst and best PMMS ratio equal the "
                 "hand-derived values",
                 (product_value, min(pmms), max(pmms)) == expect["values"],
                 ", ".join(map(show, expect["values"])))
    bad = tuple(bundle(names, part) for part in expect["bad"])
    good = tuple(bundle(names, part) for part in expect["good"])
    report.check("the named allocation is MNW and violates k/(k+D)",
                 bad in rows and rows[bad][0] < bound,
                 f"{show(rows[bad][0]) if bad in rows else 'not MNW'} < "
                 f"{show(bound)}")
    report.check("the named alternative (same Nash product) is MNW and "
                 "k/(k+D)-PMMS", good in rows and rows[good][0] >= bound)
    report.check("every MNW allocation meets the EFX guarantee",
                 all(row[1] >= k / (2*k-1) for row in rows.values()))
    report.check("one MNW allocation meets all three guarantees",
                 any(pm >= bound and ef >= k / (2*k-1) and mm >= floor_mms
                     for pm, ef, mm in rows.values()))
    report.control("every MNW allocation of this instance is k/(k+D)-PMMS",
                   min(pmms) >= bound)
    return rows


def check_enumerated_witness(report, k, t, agents=2):
    """Section 3 instance rebuilt as matroids and enumerated in full."""
    data = witness(k, t, agents)
    goods = data["goods"]
    ranks = [rank_table(list(range(goods)), t)]
    ranks += [rank_table([None] * goods, 0)] * (agents - 1)
    _, rows = analyse(k, ranks, goods)
    count = factorial(goods)
    for size in data["target"]:
        count //= factorial(size)
    report.check(
        f"k = {show(k)}, t = {t}, {agents} agents, {goods} goods: "
        f"enumeration agrees with the size analysis",
        len(rows) == count
        and all(tuple(part.bit_count() for part in b) == data["target"]
                for b in rows)
        and set(rows.values()) == {(data["pmms"], data["efx"], data["mms"])}
        and all(is_matroid_rank(rank, goods) for rank in ranks),
        f"{count} MNW allocations, all with PMMS {show(data['pmms'])}, "
        f"EFX {show(data['efx'])}, MMS {show(data['mms'])}")


# --------------------------------------------------------------------------

HAND_VALUES = {   # k: (D, k/(k+D)), computed by hand from one period
    "2": ("1/2", "4/5"), "3": ("1", "3/4"), "4": ("3/2", "8/11"),
    "3/2": ("1/3", "9/11"), "5/2": ("1", "5/7"), "7/2": ("4/3", "21/29"),
    "4/3": ("1/4", "16/19"), "5/3": ("1/2", "10/13"),
    "401/100": ("2", "401/601"),
}

MMS_EXAMPLES = [  # (k, t, agents, hand-computed MMS ratio of agent 1)
    ("2", 3, 3, "3/4"), ("3", 2, 4, "2/3"), ("5/2", 2, 3, "5/7"),
    ("7/2", 3, 2, "21/29"),
]


def main(arguments):
    report = Report()
    extra = []
    for text in arguments:
        try:
            k = Fraction(text)
        except (ValueError, ZeroDivisionError):
            k = None
        if k is None or not 1 < k <= 100 or k.denominator > 200:
            print(f"cannot use {text!r}: need a rational 1 < k <= 100 with "
                  f"denominator at most 200", file=sys.stderr)
            return 2
        extra.append(k)

    print("== 1-3. The constant D(k) and the witness family ==")
    for text, expected in HAND_VALUES.items():
        k = Fraction(text)
        check_defect(report, k, tuple(map(Fraction, expected)))
        check_witness_family(report, k)
    for k in extra:
        check_defect(report, k)
        check_witness_family(report, k)

    print("== 3. Three agents and MMS examples (size analysis) ==")
    for text, t in (("2", 2), ("3/2", 3), ("7/2", 1), ("5/3", 2)):
        data = witness(Fraction(text), t, agents=3)
        report.check(f"k = {text}, t = {t}: {data['target']} is the unique "
                     f"MNW size vector of {data['goods']} goods",
                     data["optimal"] == [data["target"]])
    for text, t, agents, expected in MMS_EXAMPLES:
        k = Fraction(text)
        data = witness(k, t, agents)
        y = data["y"]
        # With at least y - t agents the balanced partition has parts of
        # y - 1 >= t goods, so the share of agent 1 is (k-1)t + y - 1.
        closed_form = agents >= y - t
        report.check(
            f"k = {text}, sizes {data['target']}: unique MNW size vector, "
            f"MMS ratio {expected}"
            + (" = kt/((k-1)t + y - 1)" if closed_form else "")
            + f", at least {show(mms_threshold(k))}",
            data["optimal"] == [data["target"]]
            and data["mms"] == Fraction(expected)
            and (not closed_form
                 or data["mms"] == k * t / ((k - 1) * t + y - 1))
            and data["mms"] >= mms_threshold(k))

    print("== 4. Explicit matroid instances, full enumeration ==")
    names = ["a", "b", "c", "d", "o"]
    other = ([None, None, None, None, "o"], 1)
    expect = {"values": (Fraction(12), Fraction(3, 4), ONE),
              "bad": ("ab", "cdo"), "good": ("abc", "do")}
    check_tied_instance(
        report, "five goods, agent 1 owns two parallel goods", Fraction(2),
        names, [(["p", "p", "p", "p", "q"], 2), other], expect)
    check_tied_instance(
        report, "five goods, agent 1 owns a nonloop and a loop", Fraction(2),
        names, [(["p", None, "p", None, "q"], 2), other], expect)
    check_tied_instance(
        report, "four goods, exchange of a whole independent bundle",
        Fraction(5), ["a", "b", "y", "z"],
        [(["p", "p", "q", "r"], 3), ([None, None, "q", "r"], 2)],
        {"values": (Fraction(60), Fraction(3, 5), ONE),
         "bad": ("ab", "yz"), "good": ("ay", "bz")})
    for text, t, agents in (("2", 2, 2), ("3/2", 3, 2), ("5/3", 2, 2),
                            ("2", 1, 3)):
        check_enumerated_witness(report, Fraction(text), t, agents)

    print("== 5. Further negative controls ==")
    k = Fraction(7, 2)
    data = witness(k, 3)
    report.control("the integer formula 2k/(3k-1) is a PMMS guarantee at "
                   "k = 7/2", data["pmms"] >= 2 * k / (3 * k - 1),
                   f"{show(data['pmms'])} < {show(2 * k / (3 * k - 1))}")
    report.control("D(7/2) = c/2, i.e. no r exceeds c/2",
                   sharp_defect(k)[0] <= (k - 1) / 2)
    report.control("a constant above k/(k+D) holds on the witness, k = 7/2",
                   data["pmms"] >= guarantee(k) + Fraction(1, 10 ** 6))
    data = witness(Fraction(2), 2, big=5)
    report.control("sizes (t, ceil(kt)+1) are also the unique optimum, "
                   "k = 2, t = 2", data["optimal"] == [data["target"]],
                   f"optimal sizes {data['optimal']}")
    report.control("a table with r(a) = r(b) = 0, r(ab) = 1 is a matroid "
                   "rank function", is_matroid_rank([0, 0, 0, 1], 2))
    report.control("a table with r(a) = 2 is a matroid rank function",
                   is_matroid_rank([0, 2], 1))

    print(f"{report.checks} checks and {report.controls} negative controls: "
          + ("all passed" if not report.failures
             else f"{len(report.failures)} FAILED"))
    return 1 if report.failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
