"""Finite comparisons of the two housing algorithms with direct stability.

Only the Python standard library is needed. No proof relies on this sample.
The score tests use exact fractions. Weight reduction is not run here.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from random import Random


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def cover(left, right, edge, optional):
    """Match all on the left and every nonoptional vertex on the right."""
    if len(left) > len(right):
        return False
    graph = [[y for y in right if edge(x, y)] for x in left]
    graph += [[y for y in right if optional(y)]] * (len(right) - len(left))
    owners = {}

    def visit(x, seen):
        for y in graph[x]:
            if y in seen:
                continue
            seen.add(y)
            if y not in owners or visit(owners[y], seen):
                owners[y] = x
                return True
        return False

    return all(visit(x, set()) for x in range(len(graph)))


def groupings(items):
    """Partition an arbitrary subset. Unused elements remain unmatched."""
    if not items:
        yield ()
        return
    a, rest = items[0], items[1:]
    for parts in groupings(rest):
        yield parts
        yield (frozenset([a]),) + parts
        for j in range(len(parts)):
            yield parts[:j] + (parts[j] | {a},) + parts[j + 1:]


def domains(houses, k, width):
    """All nonempty leaf domains of ordered bit trees, before leaf permutations."""
    if k == 0:
        yield ()
    elif k == 1 and houses:
        yield (houses,)
    elif len(houses) >= k:
        for bit in range(width):
            left = frozenset(h for h in houses if not h & (1 << bit))
            right = houses - left
            if left and right:
                for j in range(1, k):
                    for a in domains(left, j, width):
                        for b in domains(right, k - j, width):
                            yield a + b


def diversity(c, simpson):
    if not simpson:
        return sum(x > 0 for x in c.values())
    b = sum(c.values())
    return -Fraction(sum(x*x for x in c.values()), b*b) if b else -2


def compare(labels, houses, base, edges, simpson, agent, stats):
    A, U, H = range(len(labels)), range(len(houses)), range(len(base))
    n, m = len(A), len(U)
    zero = -2 if simpson else 0
    by = {h: [u for u in U if houses[u] == h] for h in H}
    colors = sorted(set(labels))
    near = {u: [a for a in A if (a, u) in edges] for u in U}

    def direct():
        # Independently form the actual matching after each proposed move.
        def score(row, h):
            c = Counter(base[h])
            c.update(labels[row[u]] for u in by[h] if row[u] is not None)
            return diversity(c, simpson)

        for row in product(*[[None] + near[u] for u in U]):
            pos = {a: u for u, a in enumerate(row) if a is not None}
            if len(pos) != sum(a is not None for a in row):
                continue
            old = [score(row, h) for h in H]
            for a, u in edges:
                tmp = [None if x == a else x for x in row]
                tmp[u] = a
                z = score(tmp, houses[u])
                x = old[houses[pos[a]]] if a in pos else zero
                y = old[houses[u]]
                if (z > x and z >= y) if agent else (z >= x and z > y):
                    break
            else:
                return True
        return False

    @cache
    def value(h, people):
        c = Counter(labels[a] for a in people)
        b = sum(base[h].values()) + len(people)
        if not simpson:
            return len(set(base[h]) | set(c))
        if not b:
            return -2
        q = sum(x*x for x in base[h].values())
        q += sum(2*base[h][l]*t + t*t for l, t in c.items())
        return -Fraction(q, b*b)

    def accepts(old, new):
        return new >= old if agent else new > old

    def likes(old, new):
        return new > old if agent else new >= old

    def few_agents():
        empty = frozenset()
        lists = {}
        for i in A:
            options = set(houses[u] for u in U if i in near[u])
            offers = [(value(h, frozenset([i])), h) for h in options
                      if accepts(value(h, empty), value(h, frozenset([i])))]
            lists[i] = sorted(offers, reverse=True)[:n+1]
        top = {h for offers in lists.values() for _, h in offers}
        width = max(1, (len(H) - 1).bit_length())

        def branches(k):
            # None denotes a slot assigned outside the retained houses.
            for names in product([None] + sorted(top), repeat=k):
                used = {h for h in names if h is not None}
                if len(used) + names.count(None) != k:
                    continue
                for leaves in domains(frozenset(H) - top, names.count(None), width):
                    for order in permutations(leaves):
                        it = iter(order)
                        yield used, [set(next(it)) if h is None else {h} for h in names]

        for parts in groupings(tuple(A)):
            slot = {a: i for i, S in enumerate(parts) for a in S}
            if len(parts) > len(H):
                continue
            for used, cand in branches(len(parts)):
                def safe(a, old):
                    return not any(h not in used and likes(old, z) for z, h in lists[a])

                if not all(safe(a, zero) for a in A if a not in slot):
                    continue
                for j, S in enumerate(parts):
                    cand[j] = {h for h in cand[j] if all(safe(i, value(h, S)) for i in S)}
                while all(cand):
                    opt = [max(value(h, S) for h in cand[j]) for j, S in enumerate(parts)]

                    def possible(S, h):
                        old = value(h, S)

                        def allow(who, u):
                            keep = S - {who}
                            for a in near[u]:
                                before = old if a in S else opt[slot[a]] if a in slot else zero
                                after = value(h, keep | {a})
                                if accepts(old, after) and likes(before, after):
                                    return False
                            return True

                        return cover(S, by[h], lambda i, u: i in near[u] and allow(i, u),
                                     lambda u: allow(None, u))

                    newer = [{h for h in cand[j] if possible(S, h)} for j, S in enumerate(parts)]
                    if newer == cand:
                        return True
                    stats['pruning rounds'] += 1
                    cand = newer
        return False

    def few_units():
        def baseline(l, h):
            return base[h][l] if simpson else int(base[h][l] > 0)

        ranks = [sorted({baseline(labels[i], houses[u]) for i in near[u]}) for u in U]
        for parts in groupings(tuple(U)):
            if len(parts) > len(colors):
                continue
            cls = {u: C for C in parts for u in C}
            occupied = sorted(cls)
            for levels in product(*(ranks[u][:m] if simpson else ranks[u] for u in occupied)):
                guessed = dict(zip(occupied, levels))
                counts = [Counter(cls[u] for u in by[h] if u in cls) for h in H]
                b = {(houses[u], cls[u]): guessed[u] for u in occupied}
                if any(b[houses[u], cls[u]] != guessed[u] for u in occupied):
                    continue

                def score(h, omit=None, extra=None):
                    # Reconstruct from class counts and base levels.
                    temp = counts[h].copy()
                    if omit is not None:
                        temp[omit] -= 1
                    if extra is not None:
                        C, l = extra
                        temp[C] += 1
                    q = sum(x*x for x in base[h].values()) if simpson else len(base[h])
                    for D, t in temp.items():
                        if not t:
                            continue
                        c = b[h, D] if (h, D) in b else baseline(l, h)
                        q += 2*c*t + t*t if simpson else int(c == 0)
                    if not simpson:
                        return q
                    total = sum(base[h].values()) + sum(temp.values())
                    return -Fraction(q, total*total) if total else -2

                pre = [score(h) for h in H]

                def legal(C, l):
                    if any(baseline(l, houses[u]) != guessed[u] for u in C):
                        return False
                    people = [i for i in A if labels[i] == l]

                    def allow(w, i):
                        if w is not None and i not in near[w]:
                            return False
                        old = pre[houses[w]] if w is not None else zero
                        for u in U:
                            if i not in near[u] or u == w:
                                continue
                            h = houses[u]
                            # With an internal mover the label is already counted.
                            extra = None if w is not None and houses[w] == h else (C, l)
                            z = score(h, cls.get(u), extra)
                            if accepts(pre[h], z) and likes(old, z):
                                return False
                        return True

                    return cover(C, people, allow, lambda i: allow(None, i))

                if cover(parts, colors, legal, lambda l: legal(frozenset(), l)):
                    return True
        return False

    expected = direct()
    require(few_agents() == expected, ('agents', labels, houses, base, edges, simpson, agent))
    require(few_units() == expected, ('units', labels, houses, base, edges, simpson, agent))
    stats['stable' if expected else 'infeasible'] += 1


def cases():
    # All approval graphs in the two-agent, two-unit panel.
    for labels, homes in product(((0, 0), (0, 1)), repeat=2):
        for initial in product(((), (0,), (1, 1), (2, 2, 1)), repeat=max(homes)+1):
            for mask in range(16):
                yield labels, homes, list(map(Counter, initial)), {
                    (i, u) for i in range(2) for u in range(2) if mask & (1 << (2*i+u))}
    rng = Random(261216908)
    for _ in range(180):
        n, m = rng.randint(0, 5), rng.randint(1, 5)
        labels = [rng.randrange(4) for i in range(n)]
        homes = [0]
        for _ in range(m - 1):
            homes.append(rng.randrange(max(homes) + 2))
        base = [Counter(rng.randrange(5) for _ in range(rng.randrange(9)))
                for h in range(max(homes) + 1)]
        if rng.randrange(5) == 0:
            base[0][1] += 10**25
        yield labels, homes, base, {(i, u) for i in range(n) for u in range(m)
                                    if rng.randrange(2)}


def main():
    total = Counter()
    for data in cases():
        for simpson, agent in product((False, True), repeat=2):
            compare(*data, simpson, agent, total)
        total['instances'] += 1
    require(total['instances'] == 820, 'coverage')
    require(total['stable'] + total['infeasible'] == 3280, 'missing decisions')
    require(min(total[k] for k in ('stable', 'infeasible', 'pruning rounds')) > 0,
            'incomplete outcomes')
    print('Both algorithms agree with direct deviation checks.')
    for k in sorted(total):
        print(k, total[k])


if __name__ == "__main__":
    main()
