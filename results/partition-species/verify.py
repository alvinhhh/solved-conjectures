#!/usr/bin/env python3
"""Bounded, stdlib-only checks of diagram normal forms through n=4.

Source: https://arxiv.org/pdf/2301.04252v3, Section 5.1.
Direct tests, incidence graphs, cut tests and fixed-set formulas are independent.
"""
import itertools as it
import math
from fractions import Fraction


def diagrams(size):
    """All set partitions as sorted tuples of block bitmasks (RGS recursion)."""
    if size == 0:
        yield ()
        return
    blocks = [1]

    def visit(i):
        if i == size:
            yield tuple(sorted(blocks))
            return
        bit = 1 << i
        for j in range(len(blocks)):
            blocks[j] |= bit
            yield from visit(i + 1)
            blocks[j] ^= bit
        blocks.append(bit)
        yield from visit(i + 1)
        blocks.pop()

    yield from visit(1)


def indices(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def rank(d, n):
    top = (1 << n) - 1
    return sum(bool(b & top) and bool(b >> n) for b in d)


def normal_direct(d, n):
    """Definition 5.3 literally on all induced nontrivial subsets.

    Return (normal, failing_masks), retaining all failures, not stopping at the
    first one. Connectivity is the join of the restricted kernel/cokernel.
    """
    failures = []
    for a in range(1 << n):
        if a.bit_count() < 2:
            continue
        chosen = indices(a)
        components = [{i} for i in chosen]
        for b in d:
            for row in (b & a, (b >> n) & a):
                touching = [c for c in components if any(row & (1 << i) for i in c)]
                if len(touching) > 1:
                    joined = set().union(*touching)
                    components = [c for c in components if c not in touching]
                    components.append(joined)
        if len(components) != 1:
            continue
        full = a | (a << n)
        restricted = [(b, b & full) for b in d if b & full]
        trans = [c for _, c in restricted if c & a and (c >> n) & a]
        if len(trans) == 0:
            upper = sum(c != b and bool(c & a) for b, c in restricted)
            lower = sum(c != b and bool((c >> n) & a) for b, c in restricted)
            if upper < 2 and lower < 2:
                failures.append(a)
        elif len(trans) == 1:
            if not any(c != trans[0] and c != b for b, c in restricted):
                failures.append(a)
    return not failures, failures


def row_data(d, n):
    top = (1 << n) - 1
    owner = {}
    for b in d:
        for i in indices(b):
            owner[i] = b
    is_trans = lambda b: bool(b & top) and bool(b >> n)
    return owner, is_trans


def printed_partial(d, n):
    """Definition 5.12, separate from the general subset implementation."""
    owner, trans = row_data(d, n)
    for b in d:
        if b.bit_count() != 2:
            continue
        x, y = indices(b)
        if y < n:
            if not (trans(owner[x + n]) and trans(owner[y + n])
                    and owner[x + n] != owner[y + n]):
                return False
        elif x >= n:
            if not (trans(owner[x - n]) and trans(owner[y - n])
                    and owner[x - n] != owner[y - n]):
                return False
    return True


def normal_partial_brauer(d, n):
    """Every hook faces two through ends or a through end and a singleton."""
    owner, trans = row_data(d, n)
    for b in d:
        if b.bit_count() != 2 or trans(b):
            continue
        x, y = indices(b)
        shift = n if y < n else -n
        opposite = [owner[x + shift], owner[y + shift]]
        if not any(trans(t) for t in opposite):
            return False
        if not all(trans(t) or t.bit_count() == 1 for t in opposite):
            return False
    return True


def normal_brauer(d, n):
    """Definition 5.15: aligned upper/lower hooks are additionally permitted."""
    owner, trans = row_data(d, n)
    for b in d:
        x, y = indices(b)
        if y < n:
            if b << n not in d and not (trans(owner[x + n]) and
                    trans(owner[y + n]) and owner[x + n] != owner[y + n]):
                return False
        elif x >= n:
            if b >> n not in d and not (trans(owner[x - n]) and
                    trans(owner[y - n]) and owner[x - n] != owner[y - n]):
                return False
    return True


def relabel(d, n, permutation):
    def move(b):
        ans = 0
        for i in indices(b):
            ans |= 1 << (permutation[i % n] + (n if i >= n else 0))
        return ans
    return tuple(sorted(move(b) for b in d)) if n else ()


def canonical(d, n, perms):
    return min(relabel(d, n, p) for p in perms)


def graph_of_diagram(d, n):
    """Each transversal gives marked vertices with the same integer label."""
    top = (1 << n) - 1
    matched = [b for b in d if b & top and b >> n]
    upper = [b & top for b in matched] + [b for b in d if b & top and not b >> n]
    lower = [b >> n for b in matched] + [b >> n for b in d if b >> n and not b & top]
    edges = []
    for i in range(n):
        u = next(j for j, b in enumerate(upper) if b & (1 << i))
        v = next(j for j, b in enumerate(lower) if b & (1 << i))
        edges.append((u, v))
    return tuple(edges), len(upper), len(lower), len(matched)


def graph_normal(edges, p, q, r):
    """Independent graph criterion, testing every connected edge subset."""
    n = len(edges)
    if len(set(edges)) != n:
        return False
    for sub in range(1 << n):
        if sub.bit_count() < 2:
            continue
        selected = [edges[k] for k in range(n) if sub & (1 << k)]
        reached_u = {selected[0][0]}
        reached_v = {selected[0][1]}
        changed = True
        while changed:
            changed = False
            for u, v in selected:
                if u in reached_u or v in reached_v:
                    if u not in reached_u or v not in reached_v:
                        reached_u.add(u)
                        reached_v.add(v)
                        changed = True
        if any(u not in reached_u or v not in reached_v for u, v in selected):
            continue
        outside = [edges[k] for k in range(n) if not sub & (1 << k)]
        exposed_u = {u for u in reached_u if u < r or any(x == u for x, _ in outside)}
        exposed_v = {v for v in reached_v if v < r or any(y == v for _, y in outside)}
        if len(exposed_u) < 2 and len(exposed_v) < 2:
            return False
    return True


def edge_cycles(p, q, upper_perm, lower_perm):
    unused = set(range(p * q))
    cycles = []
    while unused:
        e = min(unused)
        cyc = []
        while e in unused:
            unused.remove(e)
            cyc.append((e // q, e % q))
            e = upper_perm[e // q] * q + lower_perm[e % q]
        cycles.append(tuple(cyc))
    return cycles


def invariant_graphs(cycles, n):
    """Fixed edge sets are unions of cell orbits; edges have no labels here."""
    def rec(i, remaining, edges):
        if remaining == 0:
            yield edges
            return
        if i == len(cycles):
            return
        yield from rec(i + 1, remaining, edges)
        cyc = cycles[i]
        if len(cyc) <= remaining:
            yield from rec(i + 1, remaining - len(cyc), edges + cyc)
    yield from rec(0, n, ())


def cut_test(edges, upper_marks, lower_marks):
    """Split two junctions and discard components with other marked ends."""
    if not edges:
        return True
    n = len(edges)
    upper = {a for a, b in edges}
    lower = {b for a, b in edges}
    for u in upper:
        for v in lower:
            keep = set(range(n))
            bad = [i for i, (a, b) in enumerate(edges)
                   if (a in upper_marks and a != u) or (b in lower_marks and b != v)]
            keep.difference_update(bad)
            while bad:
                a, b = edges[bad.pop()]
                more = [i for i in keep if (a != u and a == edges[i][0])
                        or (b != v and b == edges[i][1])]
                keep.difference_update(more)
                bad.extend(more)
            for c in (0, 1):
                if len({edges[i][c] for i in keep}) != len(keep):
                    return False
    return True


def cycle_types(n, minimum=1):
    """Represent each partition by its nondecreasing list of parts."""
    if n == 0:
        yield ()
    for first in range(minimum, n + 1):
        for rest in cycle_types(n - first, first):
            yield (first,) + rest


def square(n):
    """All simultaneous row and column types on 2n vertex names."""
    m = 2*n
    ranks = [Fraction(0) for _ in range(n + 1)]
    for parts in cycle_types(m):
        centralizer = 1
        for k in set(parts):
            centralizer *= k ** parts.count(k) * math.factorial(parts.count(k))
        perm = []
        for k in parts:
            i = len(perm)
            perm.extend(range(i+1, i+k))
            perm.append(i)
        cycles = edge_cycles(m, m, perm, perm)
        for edges in invariant_graphs(cycles, n):
            marks = {a for a, b in edges} & {b for a, b in edges}
            if cut_test(edges, marks, marks):
                ranks[len(marks)] += Fraction(1, centralizer)
    return ranks


def species_burnside(n):
    """Sum over p,q,r with action S_r x S_(p-r) x S_(q-r).

    The S_r factor acts simultaneously on marked upper/lower vertices.
    Unmarked vertices can be permuted independently on the two sides.
    Vertices have positive degree. Each contribution is an exact fraction.
    """
    counts = [Fraction(0) for _ in range(n + 1)]
    terms = []
    sizes = [0] if n == 0 else range(1, n + 1)
    for p in sizes:
        for q in sizes:
            if p * q < n:
                continue
            for r in range(min(p, q) + 1):
                fixed_sum = 0
                group_order = math.factorial(r) * math.factorial(p-r) * math.factorial(q-r)
                for marked in it.permutations(range(r)):
                    for up in it.permutations(range(r, p)):
                        upper_perm = marked + up
                        for low in it.permutations(range(r, q)):
                            lower_perm = marked + low
                            cycles = edge_cycles(p, q, upper_perm, lower_perm)
                            for edges in invariant_graphs(cycles, n):
                                if len({u for u, _ in edges}) != p or len({v for _, v in edges}) != q:
                                    continue
                                if graph_normal(edges, p, q, r):
                                    fixed_sum += 1
                term = Fraction(fixed_sum, group_order)
                if term.denominator != 1:
                    raise RuntimeError("Nonintegral Burnside term")
                counts[r] += term
                terms.append({"p": p, "q": q, "rank": r, "fixed_sum": fixed_sum,
                              "group_order": group_order, "orbits": int(term)})
    return [int(c) for c in counts], terms


def product(a, b, n):
    """Concatenate two diagrams using a three-row union-find."""
    parent = list(range(3 * n))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    def unite(points):
        if points:
            for j in points[1:]:
                parent[find(j)] = find(points[0])
    for block in a:
        unite(indices(block))
    for block in b:
        unite([i + n for i in indices(block)])
    groups = {}
    for i in range(2 * n):
        vertex = i if i < n else i + n
        root = find(vertex)
        groups[root] = groups.get(root, 0) | (1 << i)
    return tuple(sorted(groups.values()))


def natural_classes(ds, n, normal_predicate, perms):
    """Exhaustive four-equation definition, independent of normal reductions."""
    lookup = {d: i for i, d in enumerate(ds)}
    mul = [[lookup[product(a, b, n)] for b in ds] for a in ds]
    relations = []
    if n <= 2 or normal_predicate is normal_partial_brauer:
        for ai in range(len(ds)):
            for bi in range(ai, len(ds)):
                found = False
                for g in range(len(ds)):
                    if mul[ai][g] != mul[g][bi]:
                        continue
                    for h in range(len(ds)):
                        if (mul[bi][h] == mul[h][ai]
                                and mul[mul[h][ai]][g] == bi
                                and mul[mul[g][bi]][h] == ai):
                            found = True
                            break
                    if found:
                        break
                if found:
                    relations.append((ai, bi))
    else:
        # The same four equations require a = (gh)a = a(gh), b = hag.
        # Group the search by g,h and check the four equations explicitly.
        pairs = set()
        for g, row in enumerate(mul):
            for h, gh in enumerate(row):
                for a, left in enumerate(mul[gh]):
                    if left != a or mul[a][gh] != a:
                        continue
                    b = mul[mul[h][a]][g]
                    if (mul[a][g] != mul[g][b] or mul[b][h] != mul[h][a]
                            or mul[mul[g][b]][h] != a or mul[mul[h][a]][g] != b):
                        raise RuntimeError("Pair enumeration failed")
                    pairs.add((min(a,b), max(a,b)))
        relations = sorted(pairs)
    parent = list(range(len(ds)))
    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for a, b in relations:
        parent[find(b)] = find(a)
    classes = {}
    for i, d in enumerate(ds):
        classes.setdefault(find(i), []).append(d)
    relation_set = set(relations)
    missed = 0
    witness = (3, 12, 16, 32)
    for group in classes.values():
        ids = sorted(lookup[d] for d in group)
        for i, a in enumerate(ids):
            for b in ids[i:]:
                if (a, b) not in relation_set:
                    raise RuntimeError("Natural relation failed transitivity")
        normals = {canonical(d, n, perms) for d in group if normal_predicate(d, n)}
        if len(normals) != 1:
            raise RuntimeError(f"Orbit count {len(normals)} in {normal_predicate.__name__}, n={n}, normals={normals}, examples={group[:5]}")
        if normal_predicate is normal_partial_brauer:
            if not any(printed_partial(d, n) for d in group):
                missed += 1
            if n == 3 and witness in group:
                expected = {relabel(witness, n, p) for p in perms}
                if len(expected) != 6 or set(group) != expected or any(printed_partial(d, n) for d in group):
                    raise RuntimeError("Unexpected class for the three-index hook")
                i = lookup[witness]
                stabilizers = [j for j in range(len(ds)) if mul[i][j] == i == mul[j][i]]
                if [ds[j] for j in stabilizers] != [(9, 18, 36)]:
                    raise RuntimeError("Unexpected stabilizer")
                print("PB3 six-element class", sorted(group), "stabilizer = identity")
    if normal_predicate is normal_partial_brauer:
        if missed != (2 if n == 3 else 0):
            raise RuntimeError("Unexpected number of classes missed by Definition 5.12")
        print("PB", n, len(classes), "classes,", missed, "missed by Definition 5.12")
    return len(classes)


def main():
    report = {"source": "https://arxiv.org/pdf/2301.04252v3", "max_n": 4,
              "mismatches": [], "rows": [], "burnside_terms": {}, "natural_check": []}
    bell = [1, 2, 15, 203, 4140]
    for n in range(5):
        ds = list(diagrams(2*n))
        if len(ds) != bell[n] or len(set(ds)) != bell[n]:
            raise RuntimeError("Set-partition enumeration failed Bell-number check")
        perms = list(it.permutations(range(n)))
        normals = {name: [set() for _ in range(n+1)] for name in ("partition", "partial_brauer", "brauer")}
        labelled = {name: [0]*(n+1) for name in normals}
        evaluated = 0
        for d in ds:
            good, failures = normal_direct(d, n)
            evaluated += sum(a.bit_count() >= 2 for a in range(1 << n))
            edges, p, q, r = graph_of_diagram(d, n)
            graph_good = graph_normal(edges, p, q, r)
            if good != cut_test(edges, set(range(r)), set(range(r))):
                raise RuntimeError('Cut test failed on ' + str((n, d)))
            if good != graph_good:
                report["mismatches"].append({"kind": "diagram_vs_graph", "n": n,
                    "diagram": d, "direct": good, "graph": graph_good, "failing_subsets": failures})
            if good:
                labelled["partition"][r] += 1
                normals["partition"][r].add(canonical(d, n, perms))
            pb = all(b.bit_count() <= 2 for b in d)
            if pb:
                pb_good = normal_partial_brauer(d, n)
                if good != printed_partial(d, n):
                    report["mismatches"].append({"kind": "partial_definition", "n": n, "diagram": d})
                if pb_good:
                    labelled["partial_brauer"][r] += 1
                    normals["partial_brauer"][r].add(canonical(d, n, perms))
            if all(b.bit_count() == 2 for b in d):
                if normal_brauer(d, n):
                    labelled["brauer"][r] += 1
                    normals["brauer"][r].add(canonical(d, n, perms))
        species, terms = species_burnside(n)
        direct = [len(s) for s in normals["partition"]]
        if species != direct:
            report["mismatches"].append({"kind": "orbit_vs_burnside", "n": n,
                                         "direct": direct, "burnside": species})
        report["burnside_terms"][str(n)] = terms
        row = {"n": n, "all_diagrams": len(ds), "subset_tests": evaluated,
               "normal_labelled_by_rank": labelled,
               "normal_orbits_by_rank": {name: [len(s) for s in ranks] for name, ranks in normals.items()},
               "partition_species_by_rank": species}
        report["rows"].append(row)
        if n <= 3:
            if square(n) != direct:
                raise RuntimeError("Simultaneous matrix action failed")
            for name, predicate, allowed in (
                ("partition", lambda d, m: normal_direct(d, m)[0], lambda d: True),
                ("partial_brauer", normal_partial_brauer, lambda d: all(b.bit_count() <= 2 for b in d)),
                ("brauer", normal_brauer, lambda d: all(b.bit_count() == 2 for b in d))):
                subset = [d for d in ds if allowed(d)]
                count = natural_classes(subset, n, predicate, perms)
                expected = sum(row["normal_orbits_by_rank"][name])
                if count != expected:
                    report["mismatches"].append({"kind": "natural_classes", "n": n,
                                                 "monoid": name, "actual": count, "normal_orbits": expected})
                report["natural_check"].append({"n": n, "monoid": name, "classes": count})
        print(n, len(ds), evaluated, row["normal_orbits_by_rank"])
    if report["mismatches"]:
        raise RuntimeError(str(report["mismatches"][:4]))
    print("PASS. Direct conjugacy and square through 3, normal forms and graph counts through 4.")


if __name__ == "__main__":
    main()
