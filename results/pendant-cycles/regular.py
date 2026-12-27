"""Construct regular colorings and check both colors at every center."""

from collections import Counter
from itertools import combinations
from random import Random
from sys import argv


def complete_coloring(h, edges):
    """Make the given graph the red graph on the blue neighbors of 2h."""
    red = [set() for _ in range(2 * h + 1)]

    def add(u, v):
        if not (u != v and v not in red[u]):
            raise ValueError('failed: u != v and v not in red[u]')
        red[u].add(v)
        red[v].add(u)

    for u, v in edges:
        add(u, v)
    # Distribute cross edges cyclically, so row sums differ by at most one.
    cursor = 0
    for b in range(h):
        for _ in range(h - len(red[b])):
            add(b, h + cursor % h)
            cursor += 1
    # Realize these row sums as BLUE degrees on A by Havel-Hakimi.
    remaining = {a: len(red[a]) for a in range(h, 2 * h)}
    blue_a = set()
    while remaining:
        order = sorted(remaining, key=lambda a: (-remaining[a], a))
        a = order[0]
        d = remaining.pop(a)
        if not (0 <= d <= len(remaining)):
            raise ValueError('failed: 0 <= d <= len(remaining)')
        for u in order[1:d + 1]:
            if not (remaining[u] > 0):
                raise ValueError('failed: remaining[u] > 0')
            remaining[u] -= 1
            blue_a.add(tuple(sorted((a, u))))
    for a, u in combinations(range(h, 2 * h), 2):
        if (a, u) not in blue_a:
            add(a, u)
    for a in range(h, 2 * h):
        add(a, 2 * h)
    if not (all(len(row) == h for row in red)):
        raise ValueError('failed: all(len(row) == h for row in red)')
    return red


def decompose(g, stats):
    """Extend, insert, or reverse a suffix and extend, as in proof.md."""
    left = set(g)
    paths = []
    while left:
        v = max(left, key=lambda u: (len(g[u] & left), -u))
        nb = sorted(g[v] & left)
        path = [v] if not nb else [nb[0], v] + nb[1:2]
        left.difference_update(path)
        while left:
            if fresh := left & g[path[-1]]:
                z = min(fresh)
                path.append(z)
            elif fresh := left & g[path[0]]:
                z = min(fresh)
                path.insert(0, z)
            else:
                for i, (u, w) in enumerate(zip(path, path[1:])):
                    if fresh := left & g[u] & g[w]:
                        z = min(fresh)
                        path.insert(i + 1, z)
                        stats["insertions"] += 1
                        break
                    if u in g[path[-1]] and (fresh := left & g[w]):
                        z = min(fresh)
                        path = path[:i + 1] + path[i + 1:][::-1] + [z]
                        stats["reversals"] += 1
                        break
                else:
                    break
            left.remove(z)
        if not (all(w in g[u] for u, w in zip(path, path[1:]))):
            raise ValueError('failed: all(w in g[u] for u, w in zip(path, path[1:]))')
        for z in left:
            if not (len(g[z].intersection(path)) <= (len(path) - 1) // 2):
                raise ValueError('failed: len(g[z].intersection(path)) <= (len(path) - 1) // 2')
            if not (len(g[path[-1]]) + len(g[z]) <= len(g) - len(paths) - 2):
                raise ValueError('failed: len(g[path[-1]]) + len(g[z]) <= len(g) - len(paths) - 2')
        if paths:
            if not (len(g) - len(g[path[-1]]) >= len(paths) + 2):
                raise ValueError('failed: len(g) - len(g[path[-1]]) >= len(paths) + 2')
        paths.append(path)
    return paths


def verify(color, v, ell, stats):
    h = len(color[v])
    k = h - ell + 1
    m = 2 * ell - 3
    a = color[v]
    b = set(range(2 * h + 1)) - a - {v}
    g = {u: color[u] & b for u in b}
    d = {u: color[u] & a for u in b}
    if not (sum(map(len, g.values())) >= h):
        raise ValueError('failed: sum(map(len, g.values())) >= h')
    paths = decompose(g, stats)
    p = paths[0]
    if len(p) >= m:
        if all(len(g[u]) == h - 1 for u in b):
            stats["complete"] += 1
            w = min(b)
            z = min(u for u in b if d[u] != d[w])
            p = [w] + sorted(b - {w, z})[:m - 2] + [z]
        else:
            stats["single"] += 1
            if len(g[p[0]]) == h - 1:
                stats["cycle_shift"] += 1
                if not (len(p) == h and p[0] in g[p[-1]]):
                    raise ValueError('failed: len(p) == h and p[0] in g[p[-1]]')
                i = next(i for i, u in enumerate(p) if len(g[u]) < h - 1)
                p = p[i:] + p[:i]
            p = p[:m]
        last = min(d[p[-1]])
        first = min(d[p[0]] - {last})
        core = p
    else:
        if len(p) == 2:
            stats["matching"] += 1
        pieces = [p]
        size = len(p)
        while size + 1 + len(paths[len(pieces)]) < m:
            nxt = paths[len(pieces)]
            pieces.append(nxt)
            size += len(nxt) + 1
        if size == m - 1:
            stats["trim_first"] += 1
            pieces[0] = pieces[0][1:]
            size -= 1
        else:
            stats["suffix"] += 1
        pieces.append(paths[len(pieces)][-(m - size - 1):])
        if not (len(pieces) <= ell - 2):
            raise ValueError('failed: len(pieces) <= ell - 2')
        stats["max_pieces"] = max(stats["max_pieces"], len(pieces))
        first = min(d[pieces[0][0]])
        used = {first}
        core = pieces[0][:]
        for i, piece in enumerate(pieces[1:], 1):
            common = d[core[-1]] & d[piece[0]]
            if not (len(common) >= i + 1):
                raise ValueError('failed: len(common) >= i + 1')
            join = min(common - used)
            core.extend([join] + piece)
            used.add(join)
        last = min(d[core[-1]] - used)
    cycle = [v, first] + core + [last]
    leaves = sorted(a.difference(cycle))[:k]
    if not (len(set(cycle)) == len(cycle) == 2 * ell):
        raise ValueError('failed: len(set(cycle)) == len(cycle) == 2 * ell')
    if not (all(w in color[u] for u, w in zip(cycle, cycle[1:] + [v]))):
        raise ValueError('failed: all(w in color[u] for u, w in zip(cycle, cycle[1:] + [v]))')
    if not (len(a.intersection(cycle)) <= ell - 1):
        raise ValueError('failed: len(a.intersection(cycle)) <= ell - 1')
    if not (len(leaves) == k and set(leaves).isdisjoint(cycle)):
        raise ValueError('failed: len(leaves) == k and set(leaves).isdisjoint(cycle)')
    if not (all(u in color[v] for u in leaves)):
        raise ValueError('failed: all(u in color[v] for u in leaves)')
    stats["witnesses"] += 1


def check_boundary():
    # An extra boundary check with h=6 (k=3, ell=4), beyond the question.
    small = Counter()
    pairs = list(combinations(range(6), 2))
    for count in range(3, len(pairs) + 1):
        for edges in combinations(pairs, count):
            verify(complete_coloring(6, edges), 12, 4, small)
    if not (small["witnesses"] == 32647):
        raise ValueError('failed: small["witnesses"] == 32647')
    print("h=6, one regular completion per labeled G with e>=3:", dict(small))


def main():
    if "--extra" in argv:
        check_boundary()
    rng = Random(261203131)
    stats = Counter()
    cases = 0
    for h in (8, 12, 16, 20, 26):
        pairs = list(combinations(range(h), 2))
        r = max(2, h // 3)
        families = [
            pairs,  # complete
            [e for e in pairs if e != (h - 3, h - 1)],  # one missing edge
            [(i, i + 1) for i in range(0, h, 2)],  # perfect matching
            [(i, j) for i, j in pairs if i < r],  # split graph
            [(i, j) for i, j in pairs if i < r] + [(r, r + 1)],
            [(i, j) for i, j in pairs if j < h // 2 + 1],  # clique and isolates
            [(i, j) for i, j in pairs if (i < h // 2) == (j < h // 2)],
            rng.sample(pairs, len(pairs) // 2),
        ]
        for edges in families:
            red = complete_coloring(h, edges)
            vertices = set(range(2 * h + 1))
            blue = [vertices - {u} - row for u, row in enumerate(red)]
            if not (all(len(row) == h for row in blue)):
                raise ValueError('failed: all(len(row) == h for row in blue)')
            for color in (red, blue):
                for v in range(2 * h + 1):
                    for ell in range(4, h // 2 + 1):
                        verify(color, v, ell, stats)
            cases += 1
    for key in ("complete", "single", "cycle_shift", "matching", "trim_first",
                "suffix", "insertions", "reversals"):
        if not (stats[key]):
            raise ValueError((key, dict(stats)))
    print("In range, both colors, every center and admissible ell:", cases,
          "regular colorings,", dict(stats))


if __name__ == "__main__":
    main()
