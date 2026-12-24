"""Reconstruct the graph from paths and leaves. Test every possible landmark set."""
from collections import deque
from itertools import combinations

VERTICES = range(12)
PATHS = ((0, 1), (0, 2, 1), (0, 3, 4, 5, 1))
LEAVES = ((0, 6, 7), (1, 8, 9), (3, 10, 11))
EDGES = [(u, v) for path in PATHS for u, v in zip(path, path[1:])]
EDGES += [(u, v) for u, a, b in LEAVES for v in (a, b)]


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def distances():
    adj = [set() for _ in VERTICES]
    for u, v in EDGES:
        check(u != v and v not in adj[u], "loop or repeated edge")
        adj[u].add(v)
        adj[v].add(u)
    core = set(VERTICES)
    while True:
        small = {x for x in core if len(adj[x] & core) < 2}
        if not small:
            break
        core -= small
    check(core == set(range(6)), "incorrect core")
    check(len(EDGES) == 13, "incorrect edge count")
    rows = []
    for w in VERTICES:
        d = {w: 0}
        queue = deque([w])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in d:
                    d[v] = d[u] + 1
                    queue.append(v)
        check(len(d) == len(VERTICES), "disconnected graph")
        rows.append([d[v] for v in VERTICES])
    return rows


def census(rows, witness, expected):
    def resolves(landmarks):
        return len({tuple(row[w] for w in landmarks) for row in rows}) == len(rows)

    check(resolves(witness), "witness collision")
    counts = [sum(resolves(w) for w in combinations(VERTICES, k)) for k in range(13)]
    check(counts == expected, ("unexpected census", counts))
    check(next(k for k, count in enumerate(counts) if count) == len(witness), "minimum")
    return counts, ["".join(str(row[w]) for w in witness) for row in rows]


def main():
    d = distances()
    for x, expected in ((2, {2}), (5, {4, 5}), (8, {8}), (9, {9})):
        check({w for w in VERTICES if d[w][x] < d[w][1]} == expected, ("support", x))
    vertex = [[d[w][v] for w in VERTICES] for v in VERTICES]
    edge = [[min(d[w][u], d[w][v]) for w in VERTICES] for u, v in EDGES]
    vc, vv = census(vertex, (6, 8, 10), [0, 0, 0, 8, 60, 198, 377, 456, 363, 190, 63, 12, 1])
    ec, ev = census(edge, (2, 4, 6, 8, 10), [0, 0, 0, 0, 0, 16, 86, 191, 226, 153, 59, 12, 1])
    print("Vertex signatures", *vv)
    print("Edge signatures", *ev)
    print("Vertex generators by size", *vc)
    print("Edge generators by size", *ec)


if __name__ == "__main__":
    main()
