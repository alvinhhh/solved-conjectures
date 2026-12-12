"""Enumerate bounded commutative integral residuated lattices on linear extensions."""

from itertools import combinations, product


def extremum(le, candidates, *, greatest):
    """Return a bound belonging to the candidates and dominating all others."""
    return next((z for z in candidates if all(
        le[t][z] if greatest else le[z][t] for t in candidates
    )), None)


def lattices(n):
    points = range(n)
    interior = list(combinations(range(1, n - 1), 2))
    for mask in range(1 << len(interior)):
        edges = {pair for i, pair in enumerate(interior) if mask & (1 << i)}
        le = [[a == b or a == 0 or b == n - 1 or (a, b) in edges
               for b in points] for a in points]
        if any(le[a][b] and le[b][c] and not le[a][c]
               for a, b, c in combinations(points, 3)):
            continue

        def bound(a, b, *, meet):
            if meet:
                choices = [x for x in points if le[x][a] and le[x][b]]
            else:
                choices = [x for x in points if le[a][x] and le[b][x]]
            return extremum(le, choices, greatest=meet)

        join = [[bound(a, b, meet=False) for b in points] for a in points]
        meet = [[bound(a, b, meet=True) for b in points] for a in points]
        if all(None not in row for row in join + meet):
            yield le, join, meet


def multiplications(le, join, meet):
    """Generate symmetric tables with unit top and join-preserving rows."""
    n = len(le)
    points = range(n)

    def extend(table):
        x = len(table)
        if x == n:
            if all(table[table[a][b]][c] == table[a][table[b][c]]
                   for a, b, c in product(points, repeat=3)):
                yield table
            return
        entries = []
        for y in points:
            if y < x:
                entries.append([table[y][x]])
            elif y == n - 1:
                entries.append([x])
            else:
                entries.append([z for z in points if le[z][meet[x][y]]])
        for row in product(*entries):
            if all(row[join[a][b]] == join[row[a]][row[b]]
                   for a, b in combinations(points, 2)):
                yield from extend(table + [row])

    yield from extend([])


def implications(le, mul):
    points = range(len(le))
    result = []
    for x in points:
        row = []
        for y in points:
            multipliers = [a for a in points if le[mul[a][x]][y]]
            r = extremum(le, multipliers, greatest=True)
            if r is None or any(le[mul[a][x]][y] != le[a][r] for a in points):
                raise ValueError("adjunction failed for a candidate")
            row.append(r)
        result.append(row)
    return result


def check_size(n):
    orders = algebras = satisfying = witnesses = 0
    for le, join, meet in lattices(n):
        orders += 1
        for mul in multiplications(le, join, meet):
            algebras += 1
            imp = implications(le, mul)
            failures = []
            for x, y in product(range(n), repeat=2):
                r, s = imp[x][y], imp[y][x]
                if mul[r][s] != meet[r][s]:
                    break
                rhs = join[mul[x][imp[s][r]]][mul[y][imp[r][s]]]
                if meet[x][y] != rhs:
                    failures.append((x, y))
            else:
                satisfying += 1
                if failures:
                    witnesses += 1
                    if n != 6 or failures != [(1, 2), (2, 1)]:
                        raise ValueError((n, failures))
                    for a, b in product(range(n), repeat=2):
                        order = a <= b and (a, b) != (1, 2)
                        value = b if a == 5 else a if b == 5 else 4 if a == b == 4 else 0
                        if le[a][b] != order or mul[a][b] != value:
                            raise ValueError("unexpected witness")
    return orders, algebras, satisfying, witnesses


if __name__ == "__main__":
    expected = [(1, 1, 1, 0), (1, 1, 1, 0), (1, 2, 2, 0), (2, 7, 7, 0),
                (7, 27, 24, 0), (39, 158, 115, 1)]
    print("size  orders  algebras  product-meet  witnesses")
    for n, targets in enumerate(expected, 1):
        found = check_size(n)
        print(n, *found)
        if found != targets:
            raise ValueError((n, targets, found))
