"""Exact finite checks for the coupling. Run with python3 -IB verify.py."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod




def require(condition, message='exact check failed'):
    if not condition:
        raise AssertionError(message)


def check(atoms, n, d):
    # Each atom is an equally likely mask. Repetition gives rational weights.
    p = [F(sum(bool(s & (1 << i)) for s in atoms), len(atoms)) for i in range(n)]
    c = 1 - d
    thresholds = [d*t/(1-t) if t < c else t for t in p]
    cuts = sorted({F(0), F(1), c, *thresholds})
    law = {}
    for s in atoms:
        for lo, hi in zip(cuts, cuts[1:]):
            u = (lo + hi) / 2
            t = sum(1 << i for i, a in enumerate(thresholds)
                    if u <= a or (u <= c and s & (1 << i)))
            if u <= c:
                require(s & t == s)
            law[t] = law.get(t, F(0)) + (hi - lo) / len(atoms)
    require(sum(law.values()) == 1)
    require(len(law) <= (n + 2)*len(set(atoms)))
    inclusion = [F(1)]
    for mask in range(1, 1 << n):
        indices = [i for i in range(n) if mask & (1 << i)]
        joint = sum((mass for t, mass in law.items() if mask & t == mask), F(0))
        inclusion.append(joint)
        base = prod(p[i] for i in indices)
        if len(indices) == 1:
            require(joint == base)
        else:
            a, b = sorted(p[i] for i in indices)[:2]
            require(joint >= a*b >= base)
            if len(indices) > 2 and all(0 < p[i] < 1 for i in indices):
                require(joint > base)
            if len(indices) == 2 and d == F(1, 4) and 0 < a and b < 1:
                disjoint = all(s & mask != mask for s in atoms)
                require((joint == base) == (b == F(1, 2) and disjoint))
    for a, x in enumerate(inclusion):
        for b, y in enumerate(inclusion):
            require(inclusion[a | b] >= x*y)
    return 1 - law.get(0, 0)


def run():
    count = 0
    for n, denominator in [(3, 4), (3, 5), (4, 3)]:
        for atoms in combinations_with_replacement(range(1 << n), denominator):
            p = [F(sum(bool(s & (1 << i)) for s in atoms), denominator)
                 for i in range(n)]
            for d in {F(1, 4), max(t*(1-t) for t in p)}:
                check(atoms, n, d)
                count += 1
    for k in range(17):
        t = F(k, 16)
        d = t*(1-t)
        require(check([1]*k + [2]*(16-k), 2, d) == 1-d)
    require(check([1, 1, 2, 4], 3, F(1, 4)) == F(3, 4))
    print(f"Passed {count} law/parameter checks, 17 sharp pairs and one sharp triple.")


if __name__ == "__main__":
    run()
