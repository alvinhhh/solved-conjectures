#!/usr/bin/env python3
"""Finite, independent checks of the prime-power projection counting claim.

Run with python3 -IB verify.py or python3 -IBO verify.py.
Standard library only, Python >= 3.10. No assertions, randomness or imports
from this project. This is finite evidence, not a proof of the theorem.

Vertices are (r, q_1, ..., q_d) in Z/(p**a) x product Z/q_j.
A center b covers b-A: these are exactly the x for which x+t=b for a
unique t in A. Codes are therefore partitions by these translates. The
exact-cover recursion below knows neither p-adic levels nor the proposed
formula. Duplicate cover masks retain distinct center identities.
"""

from functools import cache
from itertools import combinations, product
from math import gcd, prod
import hashlib
import json
import sys


class Group:
    def __init__(self, p, a, factors=()):
        if p < 2 or any(p % d == 0 for d in range(2, int(p**0.5) + 1)):
            raise ValueError("p must be prime")
        if a < 1 or any(q < 2 or gcd(p, q) != 1 for q in factors):
            raise ValueError("invalid exponent or non-coprime Q")
        self.p, self.a, self.factors = p, a, tuple(factors)
        self.moduli = (p**a,) + self.factors
        self.vertices = tuple(product(*(range(m) for m in self.moduli)))
        self.index = {x: i for i, x in enumerate(self.vertices)}
        self.n = len(self.vertices)
        self.q = prod(factors)
        self.sub = tuple(tuple(self.index[tuple((u-v) % m for u, v, m
                             in zip(x, y, self.moduli))]
                             for y in self.vertices) for x in self.vertices)
        self.add = tuple(tuple(self.index[tuple((u+v) % m for u, v, m
                             in zip(x, y, self.moduli))]
                             for y in self.vertices) for x in self.vertices)

    def point(self, r, *q):
        return self.index[(r,) + q]


def partitions(g, A):
    """Return (all codes, codes containing zero, memoized subproblems)."""
    rows = tuple(sum(1 << g.sub[b][t] for t in A) for b in range(g.n))
    incidence = [[] for _ in range(g.n)]
    parent = list(range(g.n))

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for mask in rows:
        bits, first = mask, (mask & -mask).bit_length()-1
        while bits:
            bit = bits & -bits
            v = bit.bit_length()-1
            incidence[v].append(mask)
            parent[root(v)] = root(first)
            bits ^= bit
    components = {}
    for v in range(g.n):
        r = root(v)
        components[r] = components.get(r, 0) | (1 << v)

    @cache
    def count(uncovered):
        if not uncovered:
            return 1
        v = (uncovered & -uncovered).bit_length()-1
        return sum(count(uncovered ^ row) for row in incidence[v]
                   if row & uncovered == row)

    all_codes, anchored = 1, 1
    for component in components.values():
        total = count(component)
        all_codes *= total
        anchored *= (count(component ^ rows[0])
                     if component & rows[0] else total)
    return all_codes, anchored, count.cache_info().currsize


def prediction(g, A):
    """Evaluate the claim; generate each L_i by finite subgroup closure."""
    points = tuple(g.vertices[t] for t in A)
    ell, size = 0, len(A)
    while size > 1 and size % g.p == 0:
        ell, size = ell+1, size//g.p
    if size != 1 or ell > g.a:
        raise ValueError("A must have eligible prime-power cardinality")
    levels = set()
    for x, y in combinations(points, 2):
        delta = (x[0]-y[0]) % (g.p**g.a)
        if delta:
            i = 0
            while delta % g.p == 0:
                delta, i = delta//g.p, i+1
            levels.add(i)
    info = {"levels": sorted(levels), "ell": ell, "indices": {}}
    if len({x[0] for x in points}) != len(A) or len(levels) != ell:
        return 0, 0, info
    exponent = -ell
    zero = (0,) * len(g.factors)
    for i in sorted(levels):
        generators = {tuple((u-v) % q for u, v, q
                            in zip(x[1:], y[1:], g.factors))
                      for x, y in combinations(points, 2)
                      if (x[0]-y[0]) % (g.p**i) == 0}
        subgroup, queue = {zero}, [zero]
        for x in queue:
            for y in generators:
                z = tuple((u+v) % q for u, v, q in zip(x, y, g.factors))
                if z not in subgroup:
                    subgroup.add(z)
                    queue.append(z)
        index = g.q // len(subgroup)
        info["indices"][i] = index
        inactive = sum(j not in levels for j in range(i))
        exponent += g.p**inactive * index
    if exponent < 0:
        raise ValueError("negative claimed exponent")
    anchored = g.p**exponent
    return len(A)*anchored, anchored, info


def literal_codes(g, A):
    """Independent control: try every B of required size in the definition."""
    total = anchored = 0
    for B in combinations(range(g.n), g.n//len(A)):
        chosen = set(B)
        if all(sum(g.add[x][t] in chosen for t in A) == 1
               for x in range(g.n)):
            total += 1
            anchored += 0 in chosen
    return total, anchored


def main():
    digest = hashlib.sha256()
    totals = {"cases": 0, "positive": 0, "negative": 0,
              "literal_controls": 0, "subproblems": 0, "counterexamples": 0,
              "failures": 0, "codes": 0, "containing_zero": 0}
    records, failures, counterexamples = [], [], []

    def check(g, A, label, literal=False, expected=None):
        A = tuple(sorted(A))
        if not A or len(set(A)) != len(A) or any(t < 0 or t >= g.n for t in A):
            raise ValueError("invalid subset")
        actual = partitions(g, A)
        claimed = prediction(g, A)
        reason = []
        if actual[:2] != claimed[:2]:
            reason.append("theorem")
        if actual[0] != len(A)*actual[1]:
            reason.append("translation incidence")
        if expected is not None and actual[:2] != expected:
            reason.append("known count")
        if literal:
            totals["literal_controls"] += 1
            if literal_codes(g, A) != actual[:2]:
                reason.append("literal definition")
        totals["cases"] += 1
        totals["positive" if actual[0] else "negative"] += 1
        totals["subproblems"] += actual[2]
        totals["codes"] += actual[0]
        totals["containing_zero"] += actual[1]
        payload = [g.p, g.a, g.factors, A, actual[:2], claimed[:2]]
        digest.update((json.dumps(payload, separators=(",", ":"))+"\n").encode())
        if reason:
            totals["failures"] += 1
            failure = {"label": label, "reason": reason,
                       "p": g.p, "a": g.a, "Q": g.factors,
                       "A": [g.vertices[t] for t in A],
                       "actual": actual[:2], "claimed": claimed[:2],
                       "parameters": claimed[2]}
            if len(failures) < 5:
                failures.append(failure)
            if "theorem" in reason:
                totals["counterexamples"] += 1
                if len(counterexamples) < 5:
                    counterexamples.append(failure)
        return actual[:2]

    # Entire eligible subset families, including all first-projection collisions.
    families = [(2, 1, q) for q in [(), (3,), (5,), (3, 3)]]
    families += [(2, 2, ()), (2, 2, (3,)), (2, 3, ()), (2, 4, ())]
    families += [(3, 1, q) for q in [(), (2,), (4,), (2, 2), (8,)]]
    families += [(3, 2, ()), (5, 1, ()), (5, 1, (2,))]
    for p, a, factors in families:
        g = Group(p, a, factors)
        before = totals["cases"]
        for ell in range(a+1):
            for j, A in enumerate(combinations(range(g.n), p**ell)):
                check(g, A, "complete subsets",
                      literal=g.n <= 8 or (g.n <= 12 and j < 2))
        records.append({"p": p, "a": a, "Q": factors,
                        "cases": totals["cases"]-before})

    # Complete labelings of three digit trees: f(0)=0; for noncyclic Q,
    # also fix the second label to zero and vary the remaining two freely.
    for factors in [(3,), (3, 3)]:
        g = Group(2, 3, factors)
        labels = tuple(product(*(range(q) for q in factors)))
        for name, residues in [("adjacent low", (0, 1, 2, 3)),
                               ("interleaved", (0, 1, 4, 5)),
                               ("adjacent high", (0, 2, 4, 6))]:
            before = totals["cases"]
            tails = (product(labels, repeat=3) if len(factors) == 1 else
                     ((labels[0],)+tail for tail in product(labels, repeat=2)))
            for tail in tails:
                A = [g.point(r, *q) for r, q in zip(residues, (labels[0],)+tail)]
                check(g, A, name)
            records.append({"tree": name, "Q": factors,
                            "cases": totals["cases"]-before})

    # Named controls exercise orientation, disconnectedness, and wrong premises.
    g = Group(2, 3, (3,))
    named = [
        ("interleaved deeper differences", [(0,0),(1,0),(4,1),(5,1)], (8,2)),
        ("interleaved shallower differences", [(0,0),(1,1),(4,0),(5,1)], (128,32)),
        ("disconnected adjacent", [(0,0),(2,0),(4,0),(6,0)], (4096,1024)),
        ("projection collision non-Hall", [(0,0),(0,1)], (0,0)),
        ("excess levels non-Hall", [(0,0),(1,0),(2,0),(4,0)], (0,0)),
        ("nonsymmetric translated", [(1,2),(2,0),(5,1),(6,2)], None),
    ]
    for name, points, expected in named:
        check(g, [g.point(*x) for x in points], name, expected=expected)
    g = Group(2, 3, (3, 3))
    for name, residues in [("adjacent", (0,1,2)), ("interleaved", (0,1,4))]:
        A = [g.point(r, 0, 0) for r in residues] + [g.point(0, 1, 0)]
        check(g, A, "noncyclic disconnected nonsymmetric non-Hall " + name,
              expected=(0,0))
    g = Group(2, 4, (3,))
    for residues in [(0,2,8,10), (0,1,8,9), (0,2,4,6)]:
        check(g, [g.point(r, q) for r, q in zip(residues, (0,1,2,0))],
              "four levels, separated or adjacent")

    # CRT sends x in Z/72 to (x mod 9, x mod 8). Check both displayed codes
    # in the stated x+t convention, independently of the counting formula.
    g = Group(3, 2, (8,))
    A72 = (0,1,12,23,25,47,49,60,71)
    A = tuple(g.point(x % 9, x % 8) for x in A72)
    for B72 in [(0,3,6,9,36,39,42,45), (0,3,18,21,36,39,54,57)]:
        B = {g.point(x % 9, x % 8) for x in B72}
        if not all(sum(g.add[x][t] in B for t in A) == 1 for x in range(g.n)):
            raise RuntimeError("displayed 72-vertex code is invalid")
    seventy_two = check(g, A, "CHAINS.md 72 vertices", expected=(243,27))
    passed = not totals["failures"]
    print(json.dumps({"status": "PASS" if passed else "FAIL",
                      "families": records, "totals": totals,
                      "seventy_two": {"all": seventy_two[0], "containing_zero": seventy_two[1]},
                      "counterexamples": counterexamples, "failures": failures,
                      "digest": digest.hexdigest()}, sort_keys=True))
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
