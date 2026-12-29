#!/usr/bin/env python3
"""Finite checks of power tests, interval embeddings and case counts.

Definitions: arXiv:2301.04252v3, Section 1.2, equations (1.3), (1.8).
Finite checks do not establish any assertion for arbitrary semigroups.
"""

from itertools import product
from math import lcm


FAMILIES = ((), (1,), (2,), (3,), (4,), (2, 3), (2, 4), (1, 2), (3, 4))
POWERS = tuple(range(1, 13))


def require(condition, message):
    """Raise an explicit failure, including with Python optimization enabled."""
    if not condition:
        raise RuntimeError(message)


def associative(t, n):
    return all(t[t[a*n+b]*n+c] == t[a*n+t[b*n+c]]
               for a in range(n) for b in range(n) for c in range(n))


def with_identity(t, n):
    """Use an existing identity if present; otherwise adjoin a new one."""
    for e in range(n):
        if all(t[e*n+a] == a == t[a*n+e] for a in range(n)):
            return t, n
    return tuple(t[a*n+b] if a < n and b < n else b if a == n else a
                 for a in range(n+1) for b in range(n+1)), n+1


def relations(t, n, domain):
    """Evaluate the two existential definitions over a witness domain."""
    otto, natural = set(), set()
    for a in range(n):
        for b in range(n):
            gs = [g for g in domain if t[a*n+g] == t[g*n+b]]
            hs = [h for h in domain if t[b*n+h] == t[h*n+a]]
            if gs and hs:
                otto.add((a, b))
            if any(t[t[h*n+a]*n+g] == b and t[t[g*n+b]*n+h] == a
                   for g in gs for h in hs):
                natural.add((a, b))
    return otto, natural


def power(t, n, a, k):
    result = a
    for _ in range(k-1):
        result = t[result*n+a]
    return result


def equivalence(r, n, label):
    require(all((a, a) in r for a in range(n)), label + ': reflexivity')
    require(all((b, a) in r for a, b in r), label + ': symmetry')
    require(all((a, c) in r for a, b in r for c in range(n) if (b, c) in r),
            label + ': transitivity')


def covers(a, b):
    return all(any(y % x == 0 for x in a) for y in b)


def small_semigroups():
    counts = []
    strict_lower, strict_upper = set(), set()
    inclusion_tests = power_tests = 0
    for n in range(1, 4):
        count = 0
        for t in product(range(n), repeat=n*n):
            if not associative(t, n):
                continue
            count += 1
            extended, size = with_identity(t, n)
            direct_o, direct_n = relations(extended, size, range(size))
            pairs = {(a, b) for a in range(n) for b in range(n)}
            direct_o &= pairs
            direct_n &= pairs
            internal_o, internal_n = relations(t, n, range(n))
            diagonal = {(a, a) for a in range(n)}
            require(direct_o == internal_o | diagonal, 'Otto identity elimination')
            require(direct_n == internal_n | diagonal, 'natural identity elimination')
            p = {k: [power(t, n, a, k) for a in range(n)] for k in POWERS}
            rs = {family: {(a, b) for a, b in direct_o
                          if all((p[k][a], p[k][b]) in direct_n for k in family)}
                  for family in FAMILIES}
            ss = {family: diagonal | {(a, b) for a, b in internal_o
                                        if all((p[k][a], p[k][b]) in internal_n
                                               for k in family)}
                  for family in FAMILIES}
            require(direct_o == internal_o, 'Otto entirely internal')
            equivalence(direct_n, n, 'natural')
            for family, r in rs.items():
                equivalence(r, n, 'R' + str(family))
                s = ss[family]
                equivalence(s, n, 'S' + str(family))
                require(direct_n <= s <= r <= direct_o, 'sandwich ' + str(family))
                if size == n:
                    require(s == r, 'monoid equality')
                if direct_n < r:
                    strict_lower.add(family)
                if r < direct_o:
                    strict_upper.add(family)
                for k in POWERS:
                    require(all((p[k][a], p[k][b]) in r for a, b in r),
                            'simultaneous powers ' + str((family, k)))
                    require(all((p[k][a], p[k][b]) in s for a, b in s),
                            'two-case powers ' + str((family, k)))
                    power_tests += 2
                for target in FAMILIES:
                    if covers(family, target):
                        require(r <= rs[target], 'covered inclusion ' + str((family, target)))
                        require(s <= ss[target], 'two-case implication')
                        inclusion_tests += 2
        counts.append(count)
    require(counts == [1, 8, 113], 'labelled associative table counts')
    require((2,) in strict_lower and (2,) in strict_upper,
            'nontrivial sandwich witnesses through order three')
    print('labelled associative tables, orders 1..3:', counts)
    print('families:', FAMILIES)
    print('simultaneous-power checks:', power_tests, '; covered-inclusion checks:', inclusion_tests)
    print('strict natural < R_(2) < Otto: witnessed through order three')


def semidirect_zero(indices):
    """Multiply (base, even swap mask) pairs, then adjoin an absorbing zero."""
    k = len(indices)
    masks = [s for s in range(1 << k) if s.bit_count() % 2 == 0]
    moduli = tuple(i for i in indices for _ in range(2))
    bases = tuple(product(*(range(i) for i in moduli)))
    elements = tuple((v, s) for v in bases for s in masks)
    lookup = {g: j for j, g in enumerate(elements)}

    def mul(g, h):
        v, s = g
        w, u = h
        z = tuple((v[j] + w[j ^ ((s >> (j//2)) & 1)]) % moduli[j]
                  for j in range(2*k))
        return lookup[z, s ^ u]

    order = len(elements)
    size = order+1
    table = tuple(mul(g, h) for g in elements for h in elements)
    t = tuple(order if a == order or b == order else table[a*order+b]
              for a in range(size) for b in range(size))
    identity = lookup[((0,)*(2*k), 0)]
    require(all(t[identity*size+g] == g == t[g*size+identity] for g in range(size)),
            'semidirect identity')
    inverses = []
    for g in range(order):
        candidates = [h for h in range(order)
                      if t[g*size+h] == identity == t[h*size+g]]
        require(len(candidates) == 1, 'semidirect inverses')
        inverses.append(candidates[0])
    # A generating set suffices for L_(s*g) = L_s L_g on every table column.
    generators = []
    for j, modulus in enumerate(moduli):
        if modulus > 1:
            v = tuple(int(q == j) for q in range(2*k))
            generators.append(lookup[v, 0])
    generators += [lookup[((0,)*(2*k), s)] for s in masks if s]
    reached, pending = {identity}, [identity]
    while pending:
        g = pending.pop()
        for s in generators:
            h = t[s*size+g]
            if h not in reached:
                reached.add(h)
                pending.append(h)
    require(len(reached) == order, 'semidirect generators')
    require(all(t[t[s*size+g]*size+h] == t[s*size+t[g*size+h]]
                for s in generators for g in range(size) for h in range(size)),
            'semidirect associativity via generating left translations')
    xbase = tuple(c for i in indices for c in (1 % i, 0))
    ybase = (xbase[1], xbase[0]) + xbase[2:]
    return t, size, lookup[xbase, 0], lookup[ybase, 0], inverses


def spectra():
    sources = ((2, 3), (2, 4), (1, 2), (3, 4), (2,), (3,), (4,), (5,))
    rows = {}
    for source in sources:
        t, n, x, y, inverses = semidirect_zero(source)
        spectrum = []
        for d in POWERS:
            a, b = power(t, n, x, d), power(t, n, y, d)
            # Search the actual group elements by multiplication, not divisibility.
            gs = [g for g in range(n) if t[a*n+g] == t[g*n+b]]
            hs = [h for h in range(n) if t[b*n+h] == t[h*n+a]]
            natural = any(t[t[h*n+a]*n+g] == b and t[t[g*n+b]*n+h] == a
                          for g in gs for h in hs)
            require(natural == any(g < n-1 for g in gs),
                    'natural versus direct group intertwining')
            require(all(inverses[g] in hs for g in gs if g < n-1), 'inverse intertwiner')
            # Zero is an Otto witness; it cannot satisfy the natural recovery equations.
            z = n-1
            require(t[a*n+z] == t[z*n+b] and t[b*n+z] == t[z*n+a], 'zero Otto witness')
            require(t[t[z*n+a]*n+z] != b, 'zero cannot recover a unit')
            require(natural == any(d % i == 0 for i in source), 'claimed finite spectrum')
            if natural:
                spectrum.append(d)
        rows[source] = set(spectrum)
        print('source', source, '; group order', n-1, '; direct spectrum 1..12:', spectrum)
    separated = 0
    for family in FAMILIES:
        for target in FAMILIES:
            if covers(family, target):
                continue
            witness = next((source for source, spectrum in rows.items()
                            if all(d in spectrum for d in family)
                            and not all(d in spectrum for d in target)), None)
            require(witness is not None, 'missing finite noninclusion witness ' + str((family, target)))
            separated += 1
    print('uncovered ordered family inclusions separated by direct examples:', separated)


def preorders():
    """Represent every labelled preorder of order four in one proper interval."""
    points = range(4)
    letters = (7, 11, 13, 17)
    lower, upper = (2, 3), (3, 4)
    edges = [(i, j) for i in points for j in points if i != j]
    count = 0
    for bits in product((False, True), repeat=len(edges)):
        le = {(i, i) for i in points}
        le.update(e for e, keep in zip(edges, bits) if keep)
        if any((i, k) not in le for i, j in le for h, k in le if j == h):
            continue
        count += 1
        bases = []
        for j in points:
            alternatives = set()
            conditions = {letters[j]}
            for i in range(j):
                if (j, i) in le:
                    alternatives.update(bases[i])
                if (i, j) in le:
                    conditions = {lcm(c, a) for c in conditions for a in bases[i]}
            bases.append(alternatives | conditions)
        images = [set(upper) | {2*u for u in basis} for basis in bases]
        for i, a in enumerate(images):
            require(covers(lower, a) and not covers(a, lower), 'strict lower endpoint')
            require(covers(a, upper) and not covers(upper, a), 'strict upper endpoint')
            for j, b in enumerate(images):
                require(covers(a, b) == ((i, j) in le), 'order embedding')
    require(count == 355, 'labelled preorder count')
    print('strict interval embeddings of labelled preorders of order 4:', count)


def components(degree, steps):
    """Return the least vertex of each connected component."""
    reps = list(range(degree+1))
    for step in steps:
        for start in range(degree+1-step):
            u, v = reps[start], reps[start+step]
            if u != v:
                reps = [min(u, v) if z in (u, v) else z for z in reps]
    return reps


def example(bound, steps):
    """Truncated graded monoid, reflection, and a single zero."""
    reps = [components(k, steps) for k in range(bound+1)]
    states = [(k, j, sign) for k, row in enumerate(reps)
              for j in sorted(set(row)) for sign in (0, 1)]
    ids = {s: i for i, s in enumerate(states)}
    zero = len(ids)
    states.append(None)

    def mul(left, right):
        if left is None or right is None or left[0]+right[0] > bound:
            return zero
        k, i, s = left
        d, j, r = right
        return ids[k+d, reps[k+d][i+(d-j if s else j)], s ^ r]

    t = tuple(mul(l, r) for l in states for r in states)
    n = len(states)
    require(associative(t, n), 'graded monoid associativity')
    x = ids[1, reps[1][0], 0]
    y = ids[1, reps[1][1], 0]
    return t, n, x, y


def eval_pair(t, n, x, y):
    """Return equality and the four-equation condition for one pair."""
    forward = [g for g in range(n) if t[x*n+g] == t[g*n+y]]
    reverse = [h for h in range(n) if t[y*n+h] == t[h*n+x]]
    require(forward and reverse, 'missing Otto witnesses')
    return (x == y, any(t[t[h*n+x]*n+g] == y and t[t[g*n+y]*n+h] == x
                        for g in forward for h in reverse))


def nil_pair(first_zero, d):
    """Positive powers from 1 through first_zero, with the last absorbing."""
    t = tuple(min(i+j+2, first_zero)-1
              for i in range(first_zero) for j in range(first_zero))
    v = power(t, first_zero, 0, d)
    return eval_pair(t, first_zero, v, v)


def obstructions():
    """Compute product truth values from the coordinate witnesses."""
    count = clashes = 0
    for bits in product((False, True), repeat=6):
        a = [k+1 for k, use in enumerate(bits) if use]
        examples = []
        for i, d in enumerate(a):
            row = components(d, a[:i])
            if row[0] == row[d]:
                continue
            t, n, x, y = example(d, a[:i])
            threshold = a[i-1]+1 if i else 1
            profile = []
            for j, k in enumerate(a):
                p = eval_pair(t, n, power(t, n, x, k), power(t, n, y, k))
                q = nil_pair(threshold, k)
                same, inner = p[0] and q[0], p[1] and q[1]
                require(same or inner, 'example outside R')
                require((j >= i) == inner, 'wrong internal threshold')
                require((j != i) == same, 'wrong first unequal index')
                profile.append((same, inner))
            examples.append(profile)
        examples.append([nil_pair(a[-1]+1, k) for k in a])
        count += len(examples)
        for i, early in enumerate(examples):
            for late in examples[i+1:]:
                require(any(not ((e and f) or (g and h))
                            for (e, g), (f, h) in zip(early, late)),
                        'product in R')
                clashes += 1
    require(components(5, [3, 4])[5] == 0, '3 and 4 imply 5')
    print('all subsets of 1..6: lower-bound profiles', count, 'product failures', clashes)


def main():
    small_semigroups()
    spectra()
    preorders()
    obstructions()
    print('PASS: exact finite checks only; no general theorem inferred.')


if __name__ == '__main__':
    main()
