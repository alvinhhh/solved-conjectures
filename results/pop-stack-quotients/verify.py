#!/usr/bin/env python3
"""Verify the finite quotient witness using only the tables in PROOF.md.

Run with python3 -B verify.py (also valid with -O).  Every check uses
an explicit exception, so optimization cannot disable verification.  Orders,
bounds, covers, quotient identities, and orbits are recomputed exactly.
"""

from itertools import combinations, product
import json


Q_COVERS = {
    "0": (), "a": ("0",), "b": ("a",), "c": ("0",),
    "d": ("b", "c"), "e": ("b",), "f": ("d", "e"), "1": ("f",),
}
L_COVERS = {
    "0": (), "a": ("0",), "b": ("a",), "c": ("0",),
    "d0": ("b", "c"), "d1": ("d0",), "e": ("b",),
    "f0": ("d0", "e"), "f1": ("d1", "f0"), "1": ("f1",),
}
PI = {"0": "0", "a": "a", "b": "b", "c": "c", "d0": "d",
      "d1": "d", "e": "e", "f0": "f", "f1": "f", "1": "1"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pair_table(text):
    rows = [line.split() for line in text.strip().splitlines()]
    require(all(len(row) == 4 for row in rows), "Invalid pair table")
    table = {frozenset((x, y)): (meet, join) for x, y, meet, join in rows}
    require(len(table) == len(rows), "Duplicate pair table row")
    return table


def pop_table(text):
    rows = [line.split() for line in text.strip().splitlines()]
    require(all(len(row) == 3 for row in rows), "Invalid pop table")
    table = {x: (image, int(size)) for x, image, size in rows}
    require(len(table) == len(rows), "Duplicate pop table row")
    return table


Q_PAIRS = pair_table("""
a c 0 d
b c 0 d
c e 0 f
d e b f
""")
L_PAIRS = pair_table("""
a c 0 d0
b c 0 d0
c e 0 f0
d0 e b f0
d1 e b f1
d1 f0 d0 f1
""")
Q_POP = pop_table("""
0 0 1
a 0 2
b a 3
c 0 2
d 0 2
e b 4
f b 4
1 f 5
""")
L_POP = pop_table("""
0 0 1
a 0 2
b a 3
c 0 2
d0 0 2
d1 d0 3
e b 4
f0 b 4
f1 d0 3
1 f1 4
""")


def lattice(name, covers, claimed_pairs, claimed_pop):
    elements = tuple(covers)
    down = {x: {x} for x in elements}
    for x in elements:
        pending = list(covers[x])
        while pending:
            y = pending.pop()
            require(y in covers and y != x, f"{name}: invalid edge or cycle at {x}")
            if y not in down[x]:
                down[x].add(y)
                pending.extend(covers[y])

    def leq(x, y):
        return x in down[y]

    for x, y in product(elements, repeat=2):
        require(not (x != y and leq(x, y) and leq(y, x)), f"{name}: antisymmetry")
    for x, y, z in product(elements, repeat=3):
        require(not (leq(x, y) and leq(y, z)) or leq(x, z), f"{name}: transitivity")
    require(all(leq("0", x) and leq(x, "1") for x in elements), f"{name}: endpoints")

    actual_covers = {
        x: {y for y in elements if y != x and leq(y, x)
            and not any(z != x and z != y and leq(y, z) and leq(z, x)
                        for z in elements)}
        for x in elements
    }
    require(actual_covers == {x: set(ys) for x, ys in covers.items()}, f"{name}: cover table")

    def bound(subset, lower):
        candidates = [z for z in elements if all(
            leq(z, x) if lower else leq(x, z) for x in subset)]
        extrema = [z for z in candidates if all(
            leq(w, z) if lower else leq(z, w) for w in candidates)]
        require(len(extrema) == 1, f"{name}: no unique {'meet' if lower else 'join'} of {subset}")
        return extrema[0]

    meet = {(x, y): bound((x, y), True) for x, y in product(elements, repeat=2)}
    join = {(x, y): bound((x, y), False) for x, y in product(elements, repeat=2)}
    actual_pairs = {frozenset((x, y)): (meet[x, y], join[x, y])
                    for x, y in combinations(elements, 2)
                    if not leq(x, y) and not leq(y, x)}
    require(actual_pairs == claimed_pairs, f"{name}: incomplete or incorrect incomparable-pair table")

    pop = {x: bound({x} | actual_covers[x], True) for x in elements}
    orbits = {}
    for x in elements:
        require(leq(pop[x], x) and (x == "0" or pop[x] != x), f"{name}: pop descent at {x}")
        orbit, seen, y = [], set(), x
        while y not in seen:
            seen.add(y)
            orbit.append(y)
            y = pop[y]
        require(y == "0" and orbit[-1] == "0", f"{name}: nonbottom cycle from {x}")
        orbits[x] = orbit
    require({x: (pop[x], len(orbits[x])) for x in elements} == claimed_pop,
            f"{name}: incorrect pop or orbit-size table")
    return elements, leq, meet, join, pop, orbits


def main():
    q, q_leq, q_meet, q_join, _, q_orbits = lattice("Q", Q_COVERS, Q_PAIRS, Q_POP)
    l, l_leq, l_meet, l_join, _, l_orbits = lattice("L", L_COVERS, L_PAIRS, L_POP)
    require(set(PI) == set(l) and set(PI.values()) == set(q), "Map domain or surjectivity")
    for x, y in product(l, repeat=2):
        require(not l_leq(x, y) or q_leq(PI[x], PI[y]), f"Order preservation at {x}, {y}")
        require(PI[l_meet[x, y]] == q_meet[PI[x], PI[y]], f"Meet preservation at {x}, {y}")
        require(PI[l_join[x, y]] == q_join[PI[x], PI[y]], f"Join preservation at {x}, {y}")

    classes = {y: [x for x in l if PI[x] == y] for y in q}
    require({frozenset(xs) for xs in classes.values() if len(xs) > 1}
            == {frozenset(("d0", "d1")), frozenset(("f0", "f1"))}, "Kernel classes")
    for x, y, z in product(l, repeat=3):
        if PI[x] == PI[y]:
            require(PI[l_meet[x, z]] == PI[l_meet[y, z]], "Kernel meet congruence")
            require(PI[l_join[x, z]] == PI[l_join[y, z]], "Kernel join congruence")
    for x, y in product(q, repeat=2):
        require(q_leq(x, y) == any(l_leq(a, b) for a in classes[x] for b in classes[y]),
                f"Quotient order at {x}, {y}")

    require(q_orbits["1"] == ["1", "f", "b", "a", "0"], "Q top orbit")
    require(l_orbits["1"] == ["1", "f1", "d0", "0"], "L top orbit")
    l_max = max(map(len, l_orbits.values()))
    q_max = max(map(len, q_orbits.values()))
    require((len(l), len(q), l_max, q_max) == (10, 8, 4, 5), "Witness sizes or maxima")
    require(q_max > l_max, "No counterexample")
    print(json.dumps({"verified": True, "meet_and_join_equations_each": len(l) ** 2,
                      "L": {"maximum": l_max, "orbits": l_orbits},
                      "Q": {"maximum": q_max, "orbits": q_orbits}}, indent=2))


if __name__ == "__main__":
    main()
