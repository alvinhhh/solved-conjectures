#!/usr/bin/env python3
"""Check the two-step domain test by direct composition, with the unit labelled 0.

All labelled monoids through order four, all their partial maps, all binary
relations through order three, and the seven-element domain obstruction.
No external packages or runtime assertions.
"""

from collections import deque
import itertools
import json


def check(condition, message):
    if not condition:
        raise ValueError(message)


def monoid_tables(order):
    """Yield all associative tables of the given order with identity 0."""
    if order < 1:
        raise ValueError("the order must be positive")
    cells = [(a, b) for a in range(1, order) for b in range(1, order)]
    table = [-1] * (order * order)
    for x in range(order):
        table[x] = x
        table[x * order] = x
    triples = list(itertools.product(range(1, order), repeat=3))

    def consistent():
        for a, b, c in triples:
            ab = table[a * order + b]
            bc = table[b * order + c]
            if ab < 0 or bc < 0:
                continue
            left = table[ab * order + c]
            right = table[a * order + bc]
            if left >= 0 and right >= 0 and left != right:
                return False
        return True

    def fill(index):
        if index == len(cells):
            yield tuple(table)
            return
        a, b = cells[index]
        position = a * order + b
        for value in range(order):
            table[position] = value
            if consistent():
                yield from fill(index + 1)
        table[position] = -1

    yield from fill(0)


def basic_maps(table, order):
    """Return phi_(g,h) for every ordered pair (g,h), including duplicates."""
    result = []
    for g in range(order):
        for h in range(order):
            gh = table[g * order + h]
            result.append(tuple(
                table[table[h * order + x] * order + g]
                if table[gh * order + x] == x == table[x * order + gh]
                else -1
                for x in range(order)
            ))
    return result


def direct_closure(generators, order):
    """Compute closure by composing the actual partial maps on the left."""
    identity = tuple(range(order))
    found = {identity}
    pending = deque([identity])
    for_map = tuple(set(generators))
    while pending:
        current = pending.popleft()
        for generator in for_map:
            composed = tuple(-1 if value < 0 else generator[value]
                             for value in current)
            if composed not in found:
                found.add(composed)
                pending.append(composed)
    return found



def fixed_sets(table, n):
    return {frozenset(x for x in range(n) if table[s*n+x] == x == table[x*n+s])
            for s in range(n)}


def intersection_above(family, target, universe):
    return universe.intersection(*(part for part in family if target <= part))


def parameter_maps(table, n):
    """Enumerate all restrictions that pass the first-order test."""
    universe = frozenset(range(n))
    fixed = fixed_sets(table, n)
    guards = set()
    candidates = set()
    for u, v in itertools.product(range(n), repeat=2):
        vu = table[v*n+u]
        allowed = frozenset(x for x in universe
                            if table[vu*n+x] == x == table[x*n+vu])
        image = tuple(table[table[u*n+x]*n+v] for x in range(n))
        candidates.add((allowed, image))
        for cut in fixed:
            guards.add(frozenset(x for x in allowed if image[x] in cut))
    for size in range(n+1):
        for subset in itertools.combinations(range(n), size):
            domain = frozenset(subset)
            if intersection_above(guards, domain, universe) != domain:
                continue
            for allowed, image in candidates:
                if domain <= allowed:
                    yield tuple(image[x] if x in domain else -1 for x in range(n))


def edge_mask(mapping, n):
    return sum(1 << (x*n+y) for x, y in enumerate(mapping) if y >= 0)


def relation_test(table, n, edges):
    """Run the quantifier conditions directly on an arbitrary relation."""
    def fixes(s, x):
        return table[s*n+x] == x == table[x*n+s]

    def value(u, v, x):
        return table[table[u*n+x]*n+v]

    def holds(u, v, t, x):
        return fixes(table[v*n+u], x) and fixes(t, value(u, v, x))

    domain = {x for x, _ in edges}
    if not any(all(fixes(table[v*n+u], x) and value(u, v, x) == y for x, y in edges)
               for u, v in itertools.product(range(n), repeat=2)):
        return False
    excluded = set(range(n)) - domain
    for u, v, t in itertools.product(range(n), repeat=3):
        if all(holds(u, v, t, x) for x in domain):
            excluded = {x for x in excluded if holds(u, v, t, x)}
    return not excluded


def verify(n):
    count = members = maps = relations = 0
    for table in monoid_tables(n):
        count += 1
        actual = direct_closure(basic_maps(table, n), n)
        predicted = set(parameter_maps(table, n))
        members += len(actual)
        for f in itertools.product(range(-1, n), repeat=n):
            maps += 1
            check((f in actual) == (f in predicted), ('map', table, f))
        if n <= 3:
            masks = {edge_mask(f, n) for f in actual}
            for mask in range(1 << (n*n)):
                edges = [divmod(k, n) for k in range(n*n) if mask & (1 << k)]
                check((mask in masks) == relation_test(table, n, edges),
                      ('relation', table, mask))
                relations += 1
    check((count, members) == [(1, 1), (2, 4), (11, 34), (156, 657)][n-1],
          ('table count or closure count', n, count, members))
    return dict(order=n, tables=count, members=members, maps=maps, relations=relations)


def band():
    # Labels in order 1, v, u, t, a, b, c.
    n = 7
    one, v, u, t, a, b, c = range(n)
    table = tuple(int(i) for row in ('0123456', '1111455', '2222466', '3333466',
                                     '4444444', '5555555', '6666666') for i in row)

    def mul(x, y):
        return table[x*n+y]

    for x in range(n):
        check(mul(one, x) == x == mul(x, one) == mul(x, x), 'band or unit law')
    for x, y, z in itertools.product(range(n), repeat=3):
        check(mul(x, mul(y, z)) == mul(mul(x, y), z), 'associativity')
    universe = frozenset(range(n))
    target = frozenset((a, b))
    check(intersection_above(fixed_sets(table, n), target, universe) == target | {v},
          'single-step test unexpectedly sufficient')
    actual = direct_closure(basic_maps(table, n), n)
    check(actual == set(parameter_maps(table, n)), 'two-step normal forms')
    check(tuple(x if x in target else -1 for x in range(n)) in actual,
          'missing restriction')
    return dict(order=n, members=len(actual), two_step_domain=sorted(target),
                single_step_hull=sorted(target | {v}))


if __name__ == '__main__':
    print(json.dumps(dict(exhaustive=[verify(n) for n in range(1, 5)],
                          obstruction=band()), sort_keys=True))
