"""Exact enumeration of the six-coordinate support cover."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial

class Failure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Failure(message)


def row_actions(r):
    return [tuple(sum(1 << p[i] for i in range(r) if mask & (1 << i))
                  for mask in range(1 << r))
            for p in permutations(range(r))]


def transpose(rows):
    return tuple(sum(1 << i for i, row in enumerate(rows) if row & (1 << j))
                 for j in range(6))


def to_rows(columns, r):
    return [sum(1 << j for j, column in enumerate(columns) if column & (1 << i))
            for i in range(r)]


def canonical(rows, group=None):
    columns = transpose(rows)
    if group is None:
        group = row_actions(len(rows))
    return min(tuple(sorted(g[c] for c in columns)) for g in group)


def antichain(rows):
    return all((a & b) != a and (a & b) != b for a, b in combinations(rows, 2))


def rational_rank(matrix):
    """Ordinary exact Gaussian elimination; no modular determinant bound."""
    matrix = [list(map(Fraction, row)) for row in matrix]
    height, width = len(matrix), len(matrix[0])
    pivot_row = 0
    for j in range(width):
        found = next((i for i in range(pivot_row, height) if matrix[i][j]), None)
        if found is None:
            continue
        matrix[pivot_row], matrix[found] = matrix[found], matrix[pivot_row]
        for i in range(pivot_row+1, height):
            if matrix[i][j]:
                ratio = matrix[i][j] / matrix[pivot_row][j]
                for k in range(j, width):
                    matrix[i][k] -= ratio * matrix[pivot_row][k]
        pivot_row += 1
        if pivot_row == height:
            break
    return pivot_row


def deletion_rank(rows):
    for deleted in range(6):
        differences = [[((row >> j) & 1) - ((rows[-1] >> j) & 1)
                        for j in range(6) if j != deleted] for row in rows[:-1]]
        if rational_rank(differences) != len(rows)-1:
            return False
    return True


def burnside(group, r, tick):
    """Independent orbit counts for 0,...,6 columns from permutation cycles."""
    totals = [0]*7
    for action in group:
        tick()
        remaining = set(range(1, (1 << r)-1))
        fixed = [1]+[0]*6
        while remaining:
            start = current = min(remaining)
            length = 0
            while current in remaining:
                remaining.remove(current)
                current = action[current]
                length += 1
            require(current == start, "column action is not a permutation")
            for degree in range(length, 7):
                fixed[degree] += fixed[degree-length]
        totals = [a+b for a, b in zip(totals, fixed)]
    require(all(x % len(group) == 0 for x in totals), "nonintegral Burnside count")
    return [x // len(group) for x in totals]


def generate(r, group, tick):
    levels, counts, iterations = {(): len(group)}, [1], 0
    for size in range(1, 7):
        following = {}
        for prefix in levels:
            for last in range(prefix[-1] if prefix else 1, (1 << r)-1):
                iterations += 1
                if iterations % 128 == 0:
                    tick()
                columns = prefix+(last,)
                stabilizer = 0
                for action in group:
                    image = tuple(sorted(action[c] for c in columns))
                    if image < columns:
                        break
                    stabilizer += image == columns
                else:
                    require(stabilizer > 0, "empty stabilizer")
                    following[columns] = stabilizer
        levels = following
        counts.append(len(levels))
    require(counts == burnside(group, r, tick), "canonical augmentation disagrees with Burnside")
    orbit_mass = 0
    for stabilizer in levels.values():
        require(factorial(r) % stabilizer == 0, "nonintegral orbit size")
        orbit_mass += factorial(r) // stabilizer
    require(orbit_mass == comb((1 << r)+3, 6), "column multiset coverage sum failed")
    return levels, counts, orbit_mass


def verify(supports, tick=lambda: None):
    require(type(supports) is list and len(supports) == 748,
            "expected all 748 supports")
    sizes = (3, 4, 5)
    groups = {r: row_actions(r) for r in sizes}
    supplied = {r: set() for r in sizes}
    for index, rows in enumerate(supports):
        tick()
        require(type(rows) is list and len(rows) in sizes, "bad row count at entry "+str(index))
        require(all(type(row) is int and 0 <= row < 64 for row in rows),
                "invalid six-bit row at entry "+str(index))
        r, columns = len(rows), transpose(rows)
        require(all(0 < c < (1 << r)-1 for c in columns),
                "constant column at entry "+str(index))
        require(antichain(rows), "non-antichain at entry "+str(index))
        require(deletion_rank(rows), "deletion rank failed at entry "+str(index))
        key = canonical(rows, groups[r])
        require(key not in supplied[r], "duplicate support orbit at entry "+str(index))
        supplied[r].add(key)
    report = {}
    for r in sizes:
        all_orbits, levels, raw = generate(r, groups[r], tick)
        kept, rejected = set(), {"antichain": 0, "deletion_rank": 0}
        for number, columns in enumerate(all_orbits):
            if number % 64 == 0:
                tick()
            rows = to_rows(columns, r)
            if not antichain(rows):
                rejected["antichain"] += 1
            elif not deletion_rank(rows):
                rejected["deletion_rank"] += 1
            else:
                kept.add(columns)
        missing, extra = kept-supplied[r], supplied[r]-kept
        require(not missing and not extra,
                str(r)+"-row cover mismatch: missing="+str(len(missing))+", extra="+str(len(extra)))
        report[str(r)] = {"supports": len(kept), "all_column_orbits": len(all_orbits),
                          "raw_column_multisets": raw, "levels": levels,
                          "first_rejection": rejected}
    require(sum(v["supports"] for v in report.values()) == len(supports), "total partition mismatch")
    return {"verified": True, "total_supports": len(supports), "by_rows": report}
