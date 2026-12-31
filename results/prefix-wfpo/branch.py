"""Finite checks for the subtree estimate and the approval gap.

Use only integers and fractions. The height-two checks use all choices
of two children per node. The explicit large example in section 6 is
checked by intervals, without building the tree or its ballot matrix.
Run with Python 3.10 or later.
"""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial


def need(value, reason):
    if not value:
        raise ValueError(reason)


def choices(n=3):
    # With height two each global visits two parents, two leaves apiece.
    pairs = tuple(combinations(range(n), 2))
    return tuple(tuple(n*i+j for i, pair in zip(root, branches) for j in pair)
                 for root in pairs for branches in product(pairs, repeat=2))


def unavailable(globals_):
    largest = count = 0
    for missed in product((0, 1), repeat=9):
        if not any(all(missed[i] for i in G) for G in globals_):
            count += 1
            largest = max(largest, sum(missed))
    need(largest == 5 <= 2*9//3, "unavailable leaves")
    return count


def stop_count(globals_, multiplier=2, mark_low=False):
    # One weight maximum per leaf. Each triple of sibling weights is
    # sorted, and siblings at the root are sorted up to permutations.
    rows = tuple(combinations_with_replacement(range(3), 3))
    tests = 0
    for tree in combinations_with_replacement(rows, 3):
        subtree = [sum(r[1:]) for r in tree]
        cap = sum(sorted(subtree)[1:])
        weights = sum(tree, ())
        # Test each tied maximum at the root. Equal leaves within a
        # sibling triple are interchangeable under the ordering above.
        for mark in range(3):
            if subtree[mark] != (min if mark_low else max)(subtree):
                continue
            exceptional = {j for j in range(9) if j//3 == mark or j % 3 == 2}
            need(len(exceptional) == 5, "exception count")
            for group in globals_:
                bad = [i for i in group if i in exceptional]
                good = [i for i in group if i not in exceptional]
                need(sum(weights[i] for i in group) <= cap, "maximum root sum")
                need(4*sum(weights[i] for i in bad) <= multiplier*cap*len(bad),
                     "exceptional charge")
                need(all(4*weights[i] <= cap for i in good), "ordinary charge")
                tests += 1
    return tests


def slope(d, t, q):
    v0, k0 = comb(d*d, d), comb(d*d-1, d-1)
    need(k0*d == v0, "regularity")

    def volume(j):
        return v0-comb(d*d-j, d) if j < d*d else v0

    r = (t*q + volume(t)-1)//volume(t)
    v, k = r*v0, r*k0
    u, step = r*volume(t), r*(volume(t+1)-volume(t))
    need(0 <= u-q*t < volume(t), "ceiling")
    need(step < q < k and k-q >= q-step, "tangent range")
    for j in range(2*d+2):
        need(r*volume(j) <= u+step*(j-t), "tangent")
    z, a, p0 = F(t, d), F(q, k), F(v-u, v)
    p1 = F(t*comb(d*d-t, d-1), v0)
    need(F(step, k) == p0*d*d/(d*d-t), "marginal probability")
    need(p1 == p0*t*d/(d*d-t-d+1), "one-hit probability")
    h = [(1-a)*(1-z)/p0, (1-a)*z/p1] + [F(0)]*(d-1)
    need(all(0 <= value <= 1 for value in h), "weights nonnegative")
    # Every label is priced directly, including labels that were not chosen.
    for inside in (0, 1):
        w = 0
        for j in range(d):
            types = comb(t-inside, j)*comb(d*d-t-1+inside, d-j-1)
            w += types*r*(1-h[j+inside])/q
        need(isinstance(w, F) and w == 1, "label prices")
    high = (F(k, q)-1)*(1-z) + F(k*(u-q*t), v*q)
    need(high == F(k, q)-1-F(k*(k*t-u), v*q), "upper comparison")
    return 2*d+2


def taylor(n, x):
    return sum((-x)**j / factorial(j) for j in range(n+1))


def large(tolerance=F("0.135568")):
    d, x = 10**9, F(519, 1000)
    t = 519*10**6
    need(x*d == t and 0 < t < d, "label count")
    # Each of h/n = 1/q and s/v < 1/r is at most 2^(-40).
    small = F(1, 10**12)
    need(F(1, 2**40) < small, "rounding scale")
    w = F(d*t, d*d-d+1-t)
    pmin, pmax = F("0.59511536"), F("0.59511537")
    need(x < w < 1 and pmin < taylor(9, w) < taylor(10, x) < pmax,
         "missing-label interval")
    amin, amax = F("0.7801245"), F("0.7801246")
    need(amin < (1-pmax-small)/x and (1-pmin)/x < amax, "quota interval")
    bmin, bmax = F("0.595"), F("0.596")
    need(bmin < pmin/(1-x/d) <= pmax/(1-x/d) < bmax, "increment interval")
    need(0 < bmax < amin < amax < 1, "slope order")
    need(1 < (1-amax)/(amax-bmin) and (1-amin)/(amin-bmax) < 2,
         "multiplier interval")
    finite = (1/amax-1)*(1-x)-8*small/amin
    limit = (x/(1-taylor(9, x))-1)*(1-x)
    need(tolerance < finite < limit, "claimed lower bound")
    return finite


def must_fail(action, reasons):
    try:
        action()
    except ValueError as exc:
        need(str(exc) in reasons, ("wrong failure", str(exc)))
        return
    raise ValueError("negative control accepted")


def run():
    G = choices()
    need(len(G) == len(set(G)) == 27, "global supports")
    misses, tree = unavailable(G), stop_count(G)
    # Powers of two far larger than the type counts for these examples.
    cases = [(d, 519*d//1000, 1 << (d*d+4)) for d in (30, 32, 40, 55)]
    tests = sum(slope(*case) for case in cases)
    lower = large()
    must_fail(lambda: stop_count(G, 1), {"exceptional charge"})
    must_fail(lambda: stop_count(G, mark_low=True), {"exceptional charge", "ordinary charge"})
    must_fail(lambda: slope(4, 1, 4), {"tangent range"})
    must_fail(lambda: large(F("0.135569")), {"claimed lower bound"})
    print("PASS", len(G), "supports", misses, "unavailable patterns", tree,
          "subtree charges", tests, "tangencies", len(cases)*2, "label prices", 4, "controls")
    print("finite lower certificate", lower, "> 0.135568")


if __name__ == "__main__":
    run()
