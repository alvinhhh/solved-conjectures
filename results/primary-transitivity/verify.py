"""Check the small groups and the moved-set obstruction. Python 3.10+."""
from itertools import combinations, permutations, product
from math import factorial


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def mul(f, g):
    return tuple(g[i] for i in f)


def close(gens):
    """Find all nonempty words by breadth-first extension on the right."""
    seen = set(gens)
    pending = list(seen)
    for x in pending:
        for g in gens:
            y = mul(x, g)
            if y not in seen:
                seen.add(y)
                pending.append(y)
    return frozenset(seen)


def subgroups(n):
    perms = tuple(permutations(range(n)))
    trivial = frozenset([tuple(range(n))])
    todo = [trivial]
    known = set(todo)
    for group in todo:
        for g in perms:
            larger = close(group | {g})
            if larger not in known:
                known.add(larger)
                todo.append(larger)
    return todo


def transitive(s):
    neighbors = {x: set() for x in s}
    for u, v in product(s, repeat=2):
        neighbors[mul(u, v)].add(mul(v, u))
    return all(row == neighbors[y] for row in neighbors.values() for y in row)


def small():
    for n in range(4):
        groups = subgroups(n)
        good = total = failures = 0
        for group in groups:
            bad = 0
            for t in product(range(n), repeat=n):
                bad += not transitive(close(group | {t}))
                total += 1
            require((bad == 0) == (len(group) in (1, factorial(n))), n, group, bad)
            good += bad == 0
            failures += bad
        require(len(groups) == (1, 1, 2, 6)[n], 'subgroup count')
        print(f'n={n}: {good}/{len(groups)} groups pass, {failures}/{total} pairs fail')


def obstruction(g, y):
    """Try every ordering and every completion on the moved set."""
    n = len(g)
    count = 0
    for a, b, c in permutations(y):
        mapping = dict(zip((a, b, c), (a, a, b)))
        for h in permutations(y):
            if h[2] == c:
                continue
            t = mapping.copy()
            if any(t.setdefault(g[i], value) != value for i, value in zip((a, b, c), h)):
                continue
            t = tuple(t.get(i, a) for i in range(n))
            gt = mul(g, t)
            e = gt
            for _ in range(5):
                e = mul(e, gt)
            middle = mul(e, t)
            u = mul(middle, gt)
            f = mul(u, u)
            end = mul(middle, f)
            require(mul(t, e) == t and mul(f, middle) == middle, g, t, e, f)
            require([len(set(z)) for z in (t, middle, end, mul(t, t))] == [3, 2, 1, 2], g, t)
            count += 1
    require(count, 'no completion', g, y)
    return count


def large():
    for n in range(4, 7):
        points = tuple(range(n))
        moved = witnesses = 0
        for g in permutations(points):
            for y in combinations(points, 3):
                if {g[i] for i in y} != set(y):
                    witnesses += obstruction(g, y)
                    moved += 1
        require(moved == factorial(n) * (n * (n - 1) * (n - 2) // 6 - 1),
                'moved sets', n, moved)
        print(f'n={n}: {moved} moved triples, {witnesses} valid ordered completions')


if __name__ == '__main__':
    small()
    large()
