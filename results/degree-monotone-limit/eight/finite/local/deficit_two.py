"""Verify the two-row case, retaining a failed insertion for every assignment."""
from itertools import combinations
from collections import Counter


def has_eight(g):
    d = list(map(len, g))
    def reaches(v, seen):
        seen |= 1 << v
        if seen.bit_count() == 8:
            return True
        for w in g[v]:
            if d[v] <= d[w] and not seen & (1 << w) and reaches(w, seen):
                return True
        return False
    return any(reaches(v, 0) for v in range(14))


def first_failure(peak_zero, mate):
    g = [set() for _ in range(14)]
    def add(i, j):
        g[i].add(j)
        g[j].add(i)
    for i in range(2, 10):
        add(i, 0 if i in peak_zero else 1)
        if i not in (5, 9):
            add(i, i + 1)
    for x, v in enumerate((2, 5, 6, 9), 10):
        add(x, v)
    add(10, mate)
    add(*(x for x in (11, 12, 13) if x != mate))
    if list(map(len, g)) != [4]*2 + [3]*8 + [2]*4 or has_eight(g):
        raise ValueError('unexpected starting graph', peak_zero, mate)
    for i, j in combinations(range(14), 2):
        if j not in g[i]:
            add(i, j)
            if not has_eight(g):
                return (i, j)
            g[i].remove(j)
            g[j].remove(i)
    raise ValueError('saturated graph', peak_zero, mate)


if __name__ == '__main__':
    failures = Counter()
    for zero in combinations(range(2, 10), 4):
        for mate in (11, 12, 13):
            failures[mate] += int(first_failure(zero, mate) is not None)
    if failures != {11: 70, 12: 70, 13: 70}:
        raise ValueError(failures)
    print('Two rows: 210 assignments, 210 insertion obstructions witnessed, 0 survivors.')
