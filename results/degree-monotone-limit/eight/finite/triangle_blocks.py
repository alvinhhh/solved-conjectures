"""Ready triangle blocks with direct insertion checks and optional cross-check."""
from collections import Counter
from itertools import combinations
import sys
from pathlib import Path
import runpy

FINITE = Path(__file__).resolve().parent


def build(rows):
    """Use zero to request the separate 21-vertex padding block."""
    graph = {}

    def link(x, y):
        if x == y or y in graph.get(x, ()):
            raise ValueError(("loop or duplicate", x, y))
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)

    r = rows or 3
    for i in range(r):
        for col in range(5):
            link(("r", i, col), ("r", i, col + 1))
        link(("r", i, 0), ("r", (i + 1) % r, 5))
        link(("r", i, 1), ("A", i))
        link(("r", i, 4), ("A", (i - 1) % r))
        if not rows:
            link(("r", i, 2), ("A", (i + 1) % r))
            link(("r", i, 3), ("A", (i + 2) % r))
    if not rows:
        return graph

    link(("D", 0), ("D", 1))
    by_d = ([(0, 2), (1, 3), (0, 3), (2, 2)] if r == 3
            else [(i, 2) for i in range(4)])
    for i in range(r):
        for col in (2, 3):
            if (i, col) in by_d:
                hub = ("D", by_d.index((i, col)) // 2)
            else:
                hub = ("A", (i - 2) % r)
            link(hub, ("r", i, col))

    link(("w", 0), ("w", 1))
    for i in range(2):
        link(("w", i), ("B", i))
    for j in range(4):
        link(("w", j // 2), ("h", 0, j))
    link(("h", 0, 0), ("h", 0, 1))

    for i in (1, 2):
        link(("C", i), ("B", 0))
        for k in range(3):
            for x in (("C", i), ("B", (k + 1) % 2), ("U", i, k), ("h", i, k)):
                link(("W", i, k), x)

    cycle = []
    for layer in range(3):
        for j in range(4):
            for i in range(3):
                h = ("h", i, j)
                if h in graph and len(graph[h]) < 4:
                    z = ("z", i, j, layer)
                    cycle.append(z)
                    link(h, z)
    if len(cycle) != 28:
        raise ValueError(("cycle length", len(cycle)))
    for t, z in enumerate(cycle):
        link(z, ("x", t))
        link(z, ("x", (t + 1) % len(cycle)))

    free = [x for x in sorted(graph) if x[0] in ("A", "D")
            for _ in range(4 - len(graph[x]))]
    if len(free) != 6:
        raise ValueError(("hub slots", free))
    for t, x in enumerate(free):
        link(x, ("q", t))
        for k in range(2):
            link(("q", t), ("y", t, k))
            link(("U", 1 + t // 3, t % 3), ("y", t, k))

    degrees = Counter(map(len, graph.values()))
    if degrees != {2: 40 + 2*r, 3: 40 + 4*r, 4: 22 + r, 5: 2}:
        raise ValueError(("degree counts", degrees))
    peaks = [x for x, adj in graph.items()
             if len(adj) >= 4 and all(len(graph[y]) <= len(adj) for y in adj)]
    if len(peaks) < 3:
        raise ValueError(("peak count", peaks))
    return graph


def check(rows, n, e):
    graph = build(rows)
    vertices = sorted(graph)
    number = {v: i for i, v in enumerate(vertices)}
    adj = [{number[x] for x in graph[v]} for v in vertices]
    degree = list(map(len, adj))
    if len(graph) != n or sum(degree) != 2*e:
        raise ValueError(("counts", n, e))
    reached = {0}
    todo = [0]
    while todo:
        new = adj[todo.pop()] - reached
        todo.extend(new)
        reached.update(new)
    if len(reached) != n:
        raise ValueError(("disconnected", n))

    def forward(v, path):
        if len(path) == 8:
            return path
        for w in adj[v]:
            if w not in path and degree[w] >= degree[v]:
                found = forward(w, path + (w,))
                if found:
                    return found

    def through(v, path, allow_seven=False):
        # Build the prefix backwards, trying every continuation at its end.
        if allow_seven and len(path) == 7:
            return path
        found = forward(path[-1], path)
        if found:
            return found
        for w in adj[v]:
            if w not in path and degree[w] <= degree[v]:
                found = through(w, (w,) + path, allow_seven)
                if found:
                    return found

    def validate(path, seven_end=None):
        if not path or (len(path) != 8 and not
                        (len(path) == 7 and path[-1] == seven_end)):
            raise ValueError(("missing path", path, seven_end))
        if len(set(path)) != len(path):
            raise ValueError(("repeated vertex", path))
        for a, b in zip(path, path[1:]):
            if b not in adj[a] or degree[a] > degree[b]:
                raise ValueError(("bad step", path, a, b))

    for v in range(n):
        if forward(v, (v,)):
            raise ValueError(("initial eight", v))
        degree[v] += 1
        validate(through(v, (v,), True), v)
        degree[v] -= 1
    count = 0
    for v, w in combinations(range(n), 2):
        if w in adj[v]:
            continue
        adj[v].add(w)
        adj[w].add(v)
        degree[v], degree[w] = len(adj[v]), len(adj[w])
        path = through(v, (v,)) or through(w, (w,))
        if not path:
            raise ValueError(("failed insertion", n, vertices[v], vertices[w]))
        validate(path)
        count += 1
        adj[v].remove(w)
        adj[w].remove(v)
        degree[v], degree[w] = len(adj[v]), len(adj[w])
    if count != n*(n-1)//2 - e:
        raise ValueError(("coverage", n, count))
    print(n, e, count)
    return count


if __name__ == "__main__":
    if sys.argv[1:] == ["--reference"]:
        # Override only the generator in this instance of the verifier.
        reference = runpy.run_path(str(FINITE / "small_witnesses.py"))["verify"]
        reference.__globals__["build"] = build
        def check(rows, n, e):
            return reference(n, e, rows)
    elif sys.argv[1:]:
        raise ValueError("Optional argument: --reference")
    total = 0
    for r in range(3, 8):
        n, e = 104 + 7*r, 149 + 10*r
        if 7*e - 10*n != 3:
            raise ValueError(("excess", n, e))
        total += check(r, n, e)
    print("Triangle block insertions:", total)
    print("Padding block insertions:", check(0, 21, 30))
