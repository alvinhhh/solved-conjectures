#!/usr/bin/env python3
"""Exact checks of the two slot rules and the finite first-order construction."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
import sys


def require(ok, what):
    if not ok:
        raise ValueError(what)


def mean(law, f=lambda x: x):
    return sum((p * f(s) for s, p in enumerate(law)), F(0))


def serve(inputs):
    return [inputs[0] + inputs[1], *inputs[2:], F(0)]


def mix(d, p):
    return serve([comb(d, i) * p**i * (1 - p)**(d - i) for i in range(d + 1)])


def keep(d, law, fault=False):
    p = mean(law) / d
    incoming = [F(0)] * (d + 1)
    for s, w in enumerate(law):
        if not w:
            continue
        b = F(s, d)
        donor = b if fault else p
        for lost, pr in ((0, 1 - b), (1, b)):
            for extra, prob in ((0, 1 - donor), (1, donor)):
                if pr and prob:
                    incoming[s - lost + extra] += w * pr * prob
    require(sum(incoming) == 1 and min(incoming) >= 0, "invalid transition")
    require(mean(incoming) == mean(law), "free count before service")
    return serve(incoming)


def layer_check(d, j, law, after):
    mu = mean(law)
    p = mu / d
    b = max(0, d - j)
    q = F(b, d)
    excess = mu - b
    v = mean(law, lambda s: (s - mu)**2)
    rising = lambda s: s * (s + 1)
    cubic = lambda s: s * (s + 1) * (s + 2)
    h = mean(law, rising) - rising(b)
    nxt = mean(after, rising) - rising(max(0, b - 1))
    require(excess >= 0 and h >= 0, "deterministic baseline")
    require(nxt == h - 2 * excess + 2 * p * (1 - p) - 2 * v / d, "second moment")
    rho = F(d - 2, d)
    e = 2 * excess * (2 * b + 2 - 2 * q + F(d - 1, d) * excess) / d
    require(e >= 0 and nxt == rho * h - 2 * excess + 2 * q * (1 - q) + e,
            "error term")
    require(mean(after, cubic) + 3 * mean(law, lambda s: s * s) <= mean(law, cubic),
            "cubic decay")


def ratio(d, t):
    a = F(d - 1, d)
    p = F(1)
    misses = base = F(0)
    for j in range(1, 2 * d + 1):
        if j <= t + 1:
            law = mix(d, p)
            require(mean(law) == d * p - 1 + (1 - p)**d, "mix recurrence")
        else:
            nxt = keep(d, law)
            layer_check(d, j - 1, law, nxt)
            law = nxt
        p = mean(law) / d
        misses += a**(j - 1) * p / d
        base += a**(j - 1) * max(0, d - j) / d**2
    require(base == a**d and misses > base, "fractional comparison")
    return 1 - misses


def parent_counts(large):
    """One layer-two group fed by the first surviving slot of three groups.

    Each first group uses its smallest or largest label. The label sent
    to this child is uniform on three possibilities. Each layer-two
    permutation determines a pair of surviving slots. Keep their order.
    """
    pick = max if large else min
    outcome = Counter()
    for labels in product(range(3), repeat=3):
        members = [3*i + j for i, j in enumerate(labels)]
        used = {3*i + (2 if large else 0) for i in range(3)}
        free = [x for x in members if x not in used]
        if free:
            used.add(pick(free))
        for a, b, _ in permutations(members):
            outcome[(int(a not in used), int(b not in used))] += 1
    require(sum(outcome.values()) == 162, "parent mass")
    return outcome


def labelled_check():
    """Compare Keep to the two independent layer-two parent experiments."""
    law = mix(3, F(2, 3))
    exact = keep(3, law)
    for large in (False, True):
        counts = parent_counts(large)
        for slot in (0, 1):
            out = Counter()
            for left, n in counts.items():
                for right, m in counts.items():
                    out[max(0, sum(left) + right[slot] - 1)] += n*m
            total = sum(out.values())
            require(total == 26244 and [F(out[s], total) for s in range(4)] == exact,
                    "two-parent labelled law")
    require(exact != mix(3, mean(law)/3), "lost dependence")
    require(exact != keep(3, law, fault=True), "dependent donor")
    try:
        layer_check(3, 2, law, keep(3, law, fault=True))
    except ValueError as err:
        require(str(err) == "second moment", "unexpected fault")
    else:
        raise ValueError("wrong transition passed the moment test")
    print("labelled parent pairs: 26244 per order and donor slot, both policies and slots")


def main():
    labelled_check()
    for d in range(2, 5):
        for t in sorted({0, d//2, d-1}):
            r = ratio(d, t)
            print("degree=%d switch=%d floor(10^9 Q)=%d" % (d, t, r * 10**9 // 1))
    for d in range(3, 21):
        p = F(1, d**3)
        law = mix(d, p)
        require(mean(keep(d, law)) > mean(mix(d, mean(law) / d)), "small input advantage")
    print("strict Keep advantage at p=1/d^3 for d=3..20")
    print("All finite checks passed.")


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit("FAIL: " + str(exc))
